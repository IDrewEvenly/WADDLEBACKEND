import requests
from bs4 import BeautifulSoup
from urllib.parse import urljoin, urlparse, urlunparse
import sqlite3
import re
import time
from collections import defaultdict, Counter, deque
import math
from flask import Flask, request, jsonify
import threading
import urllib.robotparser as robotparser
from waitress import serve
import datetime
import html
import ast
import operator

# -------------------
# Tokenizer
# -------------------
TOKEN_RE = re.compile(r"[a-z0-9]+")
STOPWORDS = {"the","and","is","in","it","of","to","a","on","for","with","that","as","at","by","an"}

def tokenize(text):
    text = text.lower()
    return TOKEN_RE.findall(text)

def clean_tokens(text):
    return [t for t in tokenize(text) if t not in STOPWORDS]

# -------------------
# Database
# -------------------
DB_PATH = "crawler_index.db"

SCHEMA = """
CREATE TABLE IF NOT EXISTS pages (
    id INTEGER PRIMARY KEY,
    url TEXT UNIQUE,
    content TEXT
);
CREATE TABLE IF NOT EXISTS postings (
    term TEXT,
    page_id INTEGER,
    tf INTEGER,
    PRIMARY KEY(term,page_id)
);
CREATE TABLE IF NOT EXISTS doc_freq (
    term TEXT PRIMARY KEY,
    df INTEGER
);
"""

def init_db():
    conn = sqlite3.connect(DB_PATH, check_same_thread=False)
    c = conn.cursor()
    c.executescript(SCHEMA)
    conn.commit()
    return conn

# -------------------
# Safe math evaluator for Answer Box
# -------------------
_ALLOWED_NODES = (
    ast.Expression, ast.BinOp, ast.UnaryOp,
    ast.Num, ast.Constant,
    ast.Add, ast.Sub, ast.Mult, ast.Div, ast.Pow, ast.Mod, ast.FloorDiv,
    ast.UAdd, ast.USub,
)
_OPS = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.Div: operator.truediv,
    ast.Pow: operator.pow,
    ast.Mod: operator.mod,
    ast.FloorDiv: operator.floordiv,
}

def _eval_ast(node):
    if isinstance(node, ast.Expression):
        return _eval_ast(node.body)
    if isinstance(node, ast.Num):
        return node.n
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
        return node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        val = _eval_ast(node.operand)
        return +val if isinstance(node.op, ast.UAdd) else -val
    if isinstance(node, ast.BinOp) and type(node.op) in _OPS:
        left = _eval_ast(node.left)
        right = _eval_ast(node.right)
        return _OPS[type(node.op)](left, right)
    raise ValueError("Unsupported expression")

def safe_eval_math(expr: str):
    tree = ast.parse(expr, mode="eval")
    for n in ast.walk(tree):
        if not isinstance(n, _ALLOWED_NODES):
            raise ValueError("Unsafe expression")
    return _eval_ast(tree)

# -------------------
# Crawler
# -------------------
HEADERS = {"User-Agent": "WADDLEBot/1.0 (+https://example.com/bot)"}

class MultiDomainCrawler:
    def __init__(self, conn, delay=0.5):
        self.conn = conn
        self.visited = set()
        self.queue = deque()
        self.delay = delay
        self.robots_cache = {}
        self.domain_last_access = {}
        self.session = requests.Session()
        self.session.headers.update(HEADERS)

    def normalize_url(self, url):
        p = urlparse(url)
        scheme = (p.scheme or "http").lower()
        netloc = p.netloc.lower()
        path = p.path or "/"
        if path != "/":
            path = re.sub(r"/+", "/", path).rstrip("/") or "/"
        return urlunparse((scheme, netloc, path, "", p.query, ""))

    def allowed_by_robots(self, url):
        p = urlparse(url)
        base = f"{p.scheme}://{p.netloc}"
        rp = self.robots_cache.get(base)
        if rp is None:
            rp = robotparser.RobotFileParser()
            try:
                rp.set_url(base + "/robots.txt")
                rp.read()
            except Exception:
                self.robots_cache[base] = None
                return True
            self.robots_cache[base] = rp
        if rp:
            try:
                return rp.can_fetch("WADDLEBot", url)
            except Exception:
                return True
        return True

    def respect_delay(self, url):
        domain = urlparse(url).netloc
        last_access = self.domain_last_access.get(domain, 0)
        elapsed = time.time() - last_access
        if elapsed < self.delay:
            time.sleep(self.delay - elapsed)
        self.domain_last_access[domain] = time.time()

    def crawl(self, seeds):
        for u in seeds:
            self.queue.append(self.normalize_url(u))
        while True:
            if not self.queue:
                time.sleep(1)
                continue
            url = self.queue.popleft()
            if url in self.visited:
                continue
            if not self.allowed_by_robots(url):
                continue
            self.respect_delay(url)
            try:
                r = self.session.get(url, timeout=8)
                if r.status_code != 200:
                    continue
                if "text/html" not in r.headers.get("Content-Type", "").lower():
                    continue
                html_text = r.text
            except Exception:
                continue
            soup = BeautifulSoup(html_text, "html.parser")
            text = soup.get_text(separator=" ", strip=True)
            tokens = clean_tokens(text)
            page_id = self.store_page(url, text)
            self.index_page(page_id, tokens)
            self.visited.add(url)
            for a in soup.find_all("a", href=True):
                link = urljoin(url, a['href'])
                link = self.normalize_url(link)
                p = urlparse(link)
                if p.scheme not in ("http", "https"):
                    continue
                if link not in self.visited and link not in self.queue:
                    self.queue.append(link)

    def store_page(self, url, content):
        c = self.conn.cursor()
        try:
            c.execute("INSERT OR IGNORE INTO pages(url,content) VALUES(?,?)", (url, content))
            c.execute("UPDATE pages SET content=? WHERE url=?", (content, url))
            self.conn.commit()
        except Exception:
            pass
        row = c.execute("SELECT id FROM pages WHERE url=?", (url,)).fetchone()
        return row[0]

    def index_page(self, page_id, tokens):
        c = self.conn.cursor()
        old_terms = {row[0] for row in c.execute("SELECT term FROM postings WHERE page_id=?", (page_id,))}
        c.execute("DELETE FROM postings WHERE page_id=?", (page_id,))
        tf = Counter(tokens)
        new_terms = set()
        for term, freq in tf.items():
            new_terms.add(term)
            c.execute("INSERT OR REPLACE INTO postings(term,page_id,tf) VALUES (?,?,?)", (term, page_id, int(freq)))
        affected = old_terms | new_terms
        for term in affected:
            df_row = c.execute("SELECT COUNT(DISTINCT page_id) FROM postings WHERE term=?", (term,)).fetchone()
            df = int(df_row[0]) if df_row else 0
            if df == 0:
                c.execute("DELETE FROM doc_freq WHERE term=?", (term,))
            else:
                c.execute("INSERT OR REPLACE INTO doc_freq(term,df) VALUES (?,?)", (term, df))
        self.conn.commit()

# -------------------
# Search
# -------------------
def search(conn, query, top=10):
    c = conn.cursor()
    tokens = clean_tokens(query)
    if not tokens:
        return []
    N_row = c.execute("SELECT COUNT(*) FROM pages").fetchone()
    N = int(N_row[0] or 1)
    scores = defaultdict(float)
    doc_len = defaultdict(float)
    for term in tokens:
        df_row = c.execute("SELECT df FROM doc_freq WHERE term=?", (term,)).fetchone()
        df = int(df_row[0]) if df_row else 0
        if df == 0: continue
        idf = math.log(N / df)
        for page_id, tf_val in c.execute("SELECT page_id, tf FROM postings WHERE term=?", (term,)):
            scores[page_id] += tf_val * idf
            doc_len[page_id] += tf_val
    ranked = sorted(((pid, (sc / (1 + math.log(1 + doc_len[pid])))) for pid, sc in scores.items()), key=lambda kv: kv[1], reverse=True)[:top]
    results = []
    for pid, score in ranked:
        row = c.execute("SELECT url, content FROM pages WHERE id=?", (pid,)).fetchone()
        if not row: continue
        url, content = row
        snippet = make_snippet(content, tokens)
        results.append({"id": pid, "url": url, "score": float(score), "snippet": snippet})
    return results

def make_snippet(content, tokens):
    if not content: return ""
    cl = content
    low = cl.lower()
    idx = -1
    for t in tokens:
        j = low.find(t)
        if j != -1 and (idx == -1 or j < idx):
            idx = j
    if idx == -1:
        snippet_raw = cl[:300]
    else:
        start = max(0, idx - 150)
        end = min(len(cl), idx + 150)
        snippet_raw = cl[start:end]
    escaped = html.escape(snippet_raw)
    for t in sorted(set(tokens), key=lambda x: -len(x)):
        escaped = re.sub(r'(?i)\\b' + re.escape(t) + r'\\b', lambda m: '<b>' + m.group(0) + '</b>', escaped)
    if len(cl) > len(snippet_raw):
        escaped += '...'
    return escaped