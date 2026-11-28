#!/usr/bin/env python3
import pathlib, sys
p = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else "warden.py").expanduser().resolve()
if not p.is_file():
    sys.exit(f"no such file: {p} - cd ~ first, or pass the path")
orig = s = p.read_text()
n = 0

def sub(old, new):
    global s, n
    if new in s:
        return
    assert s.count(old) == 1, f"anchor {s.count(old)}x: {old.splitlines()[0][:70]!r}"
    s = s.replace(old, new, 1)
    n += 1

sub('CH_ALL = CH_24 + CH_5\n', '''CH_ALL = CH_24 + CH_5

DEFAULTS = dict(mode="all", iface="", eth_iface="", force=2, dwell=140,
                channels=CH_ALL, ask_cooldown=20, fps=120, eth_interval=90,
                ble="", bt_interval=45, fire_high=False, max_depth=3,
                export_dir=str(STATE))

def load_cfg():
    cfg = dict(DEFAULTS)
    try:
        raw = json.loads(CONF.read_text())
        if isinstance(raw, dict):
            cfg.update({k: v for k, v in raw.items() if k in DEFAULTS})
    except Exception:
        pass
    for k, lo, hi in (("force",1,3),("max_depth",1,6),("dwell",40,2000),("fps",30,240),
                      ("ask_cooldown",5,180),("eth_interval",30,600),("bt_interval",15,600)):
        try: cfg[k] = int(clamp(int(cfg[k]), lo, hi))
        except Exception: cfg[k] = DEFAULTS[k]
    try:
        cfg["channels"] = [int(c) for c in (cfg.get("channels") or [])
                           if int(c) in CH_ALL] or list(CH_ALL)
    except Exception:
        cfg["channels"] = list(CH_ALL)
    return cfg

def save_cfg(cfg):
    try: CONF.write_text(json.dumps({k: cfg[k] for k in DEFAULTS if k in cfg}, indent=1))
    except Exception: logerr("save_cfg")

def build_sidecar():
    if os.environ.get("WARDEN_NO_SIDECAR"): return None
    src = Path(__file__).with_name("warden_capture.rs")
    if not src.exists(): return None
    out = STATE / "warden-rs"
    if out.exists() and out.stat().st_mtime >= src.stat().st_mtime: return str(out)
    if not shutil.which("rustc"): return None
    rc, o, e = _proc(["rustc", "-O", "-o", str(out), str(src)], 180)
    return str(out) if rc == 0 else None
''')

sub('''def mac_rand(m):
    try: return bool(int(m.split(":")[0],16) & 0x02)
    except Exception: return False
''', '''def mac_rand(m):
    try: return bool(int(m.split(":")[0],16) & 0x02)
    except Exception: return False

def cod_hex(v):
    t=str(v).strip()
    try:
        n=int(t,16) if re.search(r"[a-fA-F]",t) or t.lower().startswith("0x") else int(t,10)
    except Exception: return ""
    return "%06x" % (n & 0xffffff)
''')

sub('''class Store:
    def __init__(self):
        self.ents={}; self.lock=threading.RLock()
''', '''class Store:
    def __init__(self, cls=None):
        self.cls=cls
        self.ents={}; self.lock=threading.RLock()
''')

sub('    def place(self, mac, depth, parent, **kw):',
    '    def place(self, mac, depth, parent, src="eth", **kw):')

sub('''                e = self.upsert(mac, -42, src="eth", depth=depth, parent=parent, **kw)
                if e: self.cls.run(e)
''', '''                e = self.upsert(mac, -42, src=src, depth=depth, parent=parent, **kw)
                if e and self.cls: self.cls.run(e)
''')

sub('''                e.depth = depth; e.parent = parent; e.last = now()
                self.cls.run(e); return e, True
''', '''                e.depth = depth; e.parent = parent; e.last = now()
                if self.cls: self.cls.run(e)
                return e, True
''')

sub('        self.store=Store(); self.cls=Classifier(cfg)\n',
    '        self.cls=Classifier(cfg); self.store=Store(self.cls)\n')

sub('            ne,deepened=self.store.place(n.mac,d,e.mac)\n',
    '            ne,deepened=self.store.place(n.mac,d,e.mac,src="wifi")\n')

sub('        rc,out,err=self._call("org.bluez",path,"org.bluez.Network1","Connect",uuid)\n',
    '        rc,out,err=self._call("org.bluez",path,"org.bluez.Network1","Connect","s",uuid)\n')

sub('            if p.get("UUIDs"): info["uuids"]=p["uuids"]\n',
    '            if p.get("UUIDs"): info["uuids"]=p["UUIDs"]\n')

sub('            if info.get("net_iface"): found.append("PAN "+info["net_iface"])\n',
    '''            if info.get("net_iface"): found.append("PAN "+info["net_iface"])
            if info.get("Class"): info["Class"]=cod_hex(info["Class"]) or info["Class"]
''')

sub('ble={"adapter":True,"cls":p.get("Class",""),',
    'ble={"adapter":True,"cls":cod_hex(p.get("Class","")) or "",')

sub('                d[key]=val.split()[0] if val else ""\n',
    '                d[key]=val.split()[0] if val.split() else ""\n')

sub('''        def ping(t):
            for _ in range(2 if hard else 1):
                subprocess.run(["ping","-c1","-W1","-n","-q",t],stdout=subprocess.DEVNULL,
                               stderr=subprocess.DEVNULL,timeout=2)
''', '''        def ping(t):
            for _ in range(2 if hard else 1):
                _proc(["ping","-c1","-W1","-n","-q",t],3)
''')

sub('''        for _ in range(2 if hard else 1):
            subprocess.run(["ping","-c1","-W1","-n","-q",ip],stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL,timeout=2)
''', '''        for _ in range(2 if hard else 1):
            _proc(["ping","-c1","-W1","-n","-q",ip],3)
''')

assert "def load_cfg" in s and s.count("def main(") == 1
try:
    compile(s, str(p), "exec")
except SyntaxError as ex:
    sys.exit(f"patch broke syntax ({ex}); file untouched")
p.with_name(p.name + ".bak").write_text(orig)
p.write_text(s)
print(f"OK {n} fixes -> {p} (backup {p.name}.bak)")
