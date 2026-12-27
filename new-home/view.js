/* The cooling plant in 3D: two chillers, tanks, pumps, pipes and the steel platforms with their stairs, and the first floor. Needs three.js r128 (three.min.js beside this file).
   chiller3d(box, options) draws inside the given box. Tapping a machine brings it close and shows its tags; tapping a tag opens its page.
   options: start (group to open first), page (tag -> address), blank (open pages in a new tab), moved (called with the group when the visitor changes the view),
   check (tags -> what still has cooling and power, see check3d in net.js; it moves the arrows and brings the impact check),
   power (true: a second picture with the boards and cables), cables ([from, to, size, length, breaker]), about (tag -> what a panel is for). One picture at a time: Cooling or Power.
   Returns { show(group), sleep(), wake(), stop() }. */
window.chiller3d = (() => {
'use strict';
return (root, options = {}) => {
const canvas = root.querySelector('canvas');

/* ------------------------------------------------------------------ numbers
   Metres. Roof: x to the east (0 = middle of the building), z to the south, y up from the roof slab.
   The chiller is drawn once in its own frame (x from the pump end to the panel end, +z = pipe side) and placed twice. */
const DECK = .90, BASE = DECK + .115, HW = 1.175, LB = 12.89, LEN = 13.475;
const SILL = BASE + .153, RAIL0 = BASE + .96, RAIL1 = BASE + 1.14, TOP = BASE + 2.5125;
const CONN = 1.539, HIGH = 3.137, PR = .1345, OVER = 4.45, JUMP = 3.56, WAY3 = 3.70, TOPP = 5.15, BLOCK = 4.0;   // pipe levels, and the height of the building block
const SX = 2.82, RX = 6.264, ZC = HW + .40;
const CH = [{ x: -20.75, z: 26.04 }, { x: 20.81, z: 26.21 }];
const fanX = i => .72 + 1.27 * i, fanZ = [-.534, .534];

/* ------------------------------------------------------------- small vectors */
const add = (a, b, k = 1) => [a[0] + b[0] * k, a[1] + b[1] * k, a[2] + b[2] * k];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const mul = (a, k) => [a[0] * k, a[1] * k, a[2] * k];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const unit = a => mul(a, 1 / (Math.hypot(...a) || 1));
const basis = d => { const A = unit(cross(Math.abs(d[1]) < .9 ? [0, 1, 0] : [1, 0, 0], d)); return [A, cross(d, A)]; };

/* ------------------------------------------------------------ mesh builder
   Every part goes into a bin per material, so the whole model is a few draw calls. */
let bins = {};
let LAYER = '';                                                // '' = always there, 'c~' = only in the Cooling picture, 'p~' = only in the Power picture
const inLayer = (l, fn) => { const keep = LAYER; LAYER = l; fn(); LAYER = keep; };
let WAY = -1;                                                 // the stretch of pipe being drawn, only for the arrows
let F = null;                                                 // local frame: [origin, x axis, y axis, z axis]
const inFrame = (o, x, y, fn, k = 1) => { const keep = F; F = [o, mul(unit(x), k), mul(unit(y), k), mul(cross(unit(x), unit(y)), k)]; fn(); F = keep; };
const inFrameIn = (o, x, fn) => { const k = Math.hypot(...F[1]); inFrame(pt(o), nv(x), F[2], fn, k); };
const pt = p => F ? add(add(add(F[0], F[1], p[0]), F[2], p[1]), F[3], p[2]) : p;
const nv = n => F ? add(add(mul(F[1], n[0]), F[2], n[1]), F[3], n[2]) : n;
const flat = (p, n) => Math.abs(n[1]) > .7 ? [p[0], p[2]] : Math.abs(n[0]) > .7 ? [p[2], p[1]] : [p[0], p[1]];

function quad(m, a, b, c, d, n, uv) {
  const N = Array.isArray(n[0]) ? n : [n, n, n, n], g = bins[LAYER + m] || (bins[LAYER + m] = { p: [], n: [], u: [] });
  const P = [a, b, c, d], U = uv || P.map((p, i) => flat(p, N[i]));
  const mid = add(add(N[0], N[1]), add(N[2], N[3]));
  const face = cross(add(c, a, -1), add(d, b, -1));
  const order = dot(face, mid) >= 0 ? [0, 1, 2, 0, 2, 3] : [0, 2, 1, 0, 3, 2];
  for (const i of order) { g.p.push(...pt(P[i])); g.n.push(...nv(N[i])); g.u.push(...U[i]); }
  if (WAY >= 0) (g.w || (g.w = [])).push(WAY, WAY, WAY, WAY, WAY, WAY);
}

function box(m, x0, x1, y0, y1, z0, z1, c = .006) {           // box with small chamfers, so edges catch the light
  const X = [x0, x1], Y = [y0, y1], Z = [z0, z1], s = [1, -1], g = i => i ? 1 : -1;
  const P = (i, j, k, ax) => [X[i] + (ax === 0 ? 0 : s[i] * c), Y[j] + (ax === 1 ? 0 : s[j] * c), Z[k] + (ax === 2 ? 0 : s[k] * c)];
  for (const i of [0, 1]) {
    quad(m, P(i, 0, 0, 0), P(i, 1, 0, 0), P(i, 1, 1, 0), P(i, 0, 1, 0), [g(i), 0, 0]);
    quad(m, P(0, i, 0, 1), P(1, i, 0, 1), P(1, i, 1, 1), P(0, i, 1, 1), [0, g(i), 0]);
    quad(m, P(0, 0, i, 2), P(1, 0, i, 2), P(1, 1, i, 2), P(0, 1, i, 2), [0, 0, g(i)]);
    if (c) for (const j of [0, 1]) {
      quad(m, P(i, j, 0, 0), P(i, j, 1, 0), P(i, j, 1, 1), P(i, j, 0, 1), unit([g(i), g(j), 0]));
      quad(m, P(i, 0, j, 0), P(i, 1, j, 0), P(i, 1, j, 2), P(i, 0, j, 2), unit([g(i), 0, g(j)]));
      quad(m, P(0, i, j, 1), P(1, i, j, 1), P(1, i, j, 2), P(0, i, j, 2), unit([0, g(i), g(j)]));
    }
  }
}

function turn(m, o, dir, prof, seg = 20, smooth = false) {    // profile [distance along axis, radius] turned round an axis
  const d = unit(dir), [A, B] = basis(d), k = prof.length - 1, fn = [];
  for (let i = 0; i < k; i++) { const ds = prof[i + 1][0] - prof[i][0], dr = prof[i + 1][1] - prof[i][1], l = Math.hypot(ds, dr) || 1; fn.push([ds / l, -dr / l]); }
  const nn = (i, s) => { if (!smooth) return fn[s]; const a = fn[Math.max(0, i - 1)], b = fn[Math.min(k - 1, i)], r = a[0] + b[0], x = a[1] + b[1], l = Math.hypot(r, x) || 1; return [r / l, x / l]; };
  const E = [...Array(seg + 1)].map((_, j) => { const t = j / seg * 2 * Math.PI; return add(mul(A, Math.cos(t)), B, Math.sin(t)); });
  for (let j = 0; j < seg; j++) for (let i = 0; i < k; i++) {
    const P = (e, q) => add(add(o, d, prof[q][0]), e, prof[q][1]), N = (e, n) => add(mul(e, n[0]), d, n[1]), n0 = nn(i, i), n1 = nn(i + 1, i);
    quad(m, P(E[j], i), P(E[j + 1], i), P(E[j + 1], i + 1), P(E[j], i + 1), [N(E[j], n0), N(E[j + 1], n0), N(E[j + 1], n1), N(E[j], n1)],
      [[j / seg, prof[i][0]], [(j + 1) / seg, prof[i][0]], [(j + 1) / seg, prof[i + 1][0]], [j / seg, prof[i + 1][0]]]);
  }
}
const cyl = (m, a, b, r, seg = 14, r2 = r) => { const d = add(b, a, -1), l = Math.hypot(...d); turn(m, a, d, [[0, 0], [0, r], [l, r2], [l, 0]], seg); };
const torus = (m, o, dir, R, r, seg = 28, k = 8) => turn(m, o, dir, [...Array(k + 1)].map((_, i) => { const t = i / k * 2 * Math.PI; return [-Math.sin(t) * r, R + Math.cos(t) * r]; }).reverse(), seg, true);

function pipe(m, pts, r, { seg = 20, v0 = 0, us = 1, vs = 1 } = {}) {  // tube with mitred joints, like real cladding elbows
  const D = []; for (let i = 0; i < pts.length - 1; i++) D.push(unit(add(pts[i + 1], pts[i], -1)));
  let A, B, v = v0;
  D.forEach((d, i) => {
    if (!i) [A, B] = basis(d);
    else { const q = new THREE.Quaternion().setFromUnitVectors(new THREE.Vector3(...D[i - 1]), new THREE.Vector3(...d)); A = new THREE.Vector3(...A).applyQuaternion(q).toArray(); B = new THREE.Vector3(...B).applyQuaternion(q).toArray(); }
    const n0 = i ? unit(add(D[i - 1], d)) : d, n1 = i < D.length - 1 ? unit(add(d, D[i + 1])) : d, len = Math.hypot(...add(pts[i + 1], pts[i], -1));
    const E = [...Array(seg + 1)].map((_, j) => { const t = j / seg * 2 * Math.PI; return add(mul(A, Math.cos(t)), B, Math.sin(t)); });
    const end = (P, n, e) => { const s = -dot(e, n) * r / dot(d, n); return [add(add(P, e, r), d, s), s]; };
    for (let j = 0; j < seg; j++) {
      const [a, sa] = end(pts[i], n0, E[j]), [b, sb] = end(pts[i], n0, E[j + 1]), [c, sc] = end(pts[i + 1], n1, E[j + 1]), [e, se] = end(pts[i + 1], n1, E[j]);
      quad(m, a, b, c, e, [E[j], E[j + 1], E[j + 1], E[j]], [[j / seg * us, (v + sa) / vs], [(j + 1) / seg * us, (v + sb) / vs], [(j + 1) / seg * us, (v + len + sc) / vs], [j / seg * us, (v + len + se) / vs]]);
    }
    v += len;
  });
  return v;
}
function route(p, R = .229, g = 5) {                          // corner points -> centre line with bends of g pieces
  p = p.filter((q, i) => !i || Math.hypot(...add(q, p[i - 1], -1)) > .001); const out = [p[0]];
  for (let i = 1; i < p.length - 1; i++) {
    const a = unit(add(p[i], p[i - 1], -1)), b = unit(add(p[i + 1], p[i], -1)), ang = Math.acos(Math.max(-1, Math.min(1, dot(a, b)))); if (ang < .02) { out.push(p[i]); continue; }
    const s = add(p[i], a, -R * Math.tan(ang / 2)), w = unit(add(b, a, -dot(a, b))), c = add(s, w, R), Rc = R / Math.cos(ang / 2 / g);
    for (let j = 0; j < g; j++) { const t = (j + .5) * ang / g; out.push(add(add(c, w, -Math.cos(t) * Rc), a, Math.sin(t) * Rc)); }
  }
  out.push(p[p.length - 1]); return out;
}
/* The water. A stretch of pipe between two tees has a name: the valve or machine its water runs through (a sum if there are more), with "-" where the pipe is
   drawn against the way that valve is counted in net.js. "" is a line where the water stands still. TRACKS keeps their centre lines. */
const WAYS = [], TRACKS = []; let FLOORED = 0;
function arrows(m, c, r, uv, cuts = '') {                     // the moving arrows on a centre line, cut at the tees: a name, or [[name, tee], ..., [last name]]
  const L = Array.isArray(cuts) ? cuts : [[cuts]]; let rest = c, v = uv.v0 || 0;
  L.forEach(([name, tee], k) => {
    let part = rest; if (tee) {
      let near = 1e9, at; for (let i = 0; i < rest.length - 1; i++) { const d = add(rest[i + 1], rest[i], -1), l = Math.hypot(...d), t = Math.max(0, Math.min(l, dot(add(tee, rest[i], -1), unit(d)))), x = add(rest[i], unit(d), t), g = Math.hypot(...add(tee, x, -1)); if (g < near) { near = g; at = [i, x]; } }
      part = [...rest.slice(0, at[0] + 1), at[1]]; rest = [at[1], ...rest.slice(at[0] + 1)];
    }
    part = part.filter((q, i) => !i || Math.hypot(...add(q, part[i - 1], -1)) > .001); if (part.length < 2) return;
    let i = WAYS.indexOf(name); if (i < 0) i = WAYS.push(name) - 1; WAY = i; v = pipe(m, part, r, { ...uv, v0: v }); WAY = -1; TRACKS.push({ way: i, p: part, floor: FLOORED, net: m });
  });
}
const bead = (m, P, d, r = PR) => turn(m, add(P, unit(d), -.016), d, [[0, r - .001], [.008, r + .005], [.024, r + .005], [.032, r - .001]], 20, true);
function clad(m, way, p, R) {                                 // painted cladding, joint beads and the moving arrows on top
  const c = route(p, R);
  const v = pipe(m, c, PR);
  if (way !== undefined) arrows(m === 'blue' ? 'flowS' : 'flowR', c, PR + .0035, { us: 3, vs: .82 }, way);
  for (let i = 0; i < c.length - 1; i++) {
    const d = add(c[i + 1], c[i], -1), l = Math.hypot(...d);
    if (i) bead(m, c[i], add(unit(d), unit(add(c[i], c[i - 1], -1))), PR);
    for (let s = 2.3; s < l - .6; s += 2.3) bead(m, add(c[i], unit(d), s), d);
  }
  return v;
}
const collar = (m, P, d) => turn(m, P, d, [[0, .088], [.045, PR]], 28);  // closes the cladding at a flange

/* ------------------------------------------------------------- pipe fittings
   Drawn in a local frame: x along the pipe, y up. */
function flange(x, t = .024) {
  turn('zinc', [x, 0, 0], [1, 0, 0], [[0, .07], [0, .1425], [t, .1425], [t, .07]], 28);
}
function bolts(x0, x1) { for (let i = 0; i < 8; i++) { const a = (i + .5) / 8 * 2 * Math.PI; cyl('zinc', [x0, .12 * Math.cos(a), .12 * Math.sin(a)], [x1, .12 * Math.cos(a), .12 * Math.sin(a)], .013, 6); } }
function butterfly() {                                        // butterfly valve with a lever: the lever lies along the pipe when it is open
  flange(-.056); flange(.032); bolts(-.078, .078);
  turn('dark', [-.03, 0, 0], [1, 0, 0], [[0, .07], [0, .148], [.06, .148], [.06, .07]], 28);
  cyl('dark', [0, .14, 0], [0, .235, 0], .03, 14); cyl('zinc', [0, .235, 0], [0, .25, 0], .065, 18); cyl('zinc', [0, .25, 0], [0, .285, 0], .02, 10);
  LEVERS.push({ tag: NOW, F, floor: FLOORED });
}
const LEVERS = [], leverShape = () => { box('zinc', -.035, .17, .262, .276, -.017, .017, .003); box('dark', .16, .34, .253, .285, -.021, .021, .009); }; let NOW = '';      // NOW: the tag being drawn
function gate() {                                             // gate valve with a rising stem and a handwheel
  flange(-.135); flange(.111); bolts(-.16, -.09); bolts(.09, .16);
  turn('dosing', [-.111, 0, 0], [1, 0, 0], [[0, .126], [.06, .128], [.111, .152], [.162, .128], [.222, .126]], 24, true);
  box('dosing', -.06, .06, .05, .27, -.13, .13, .02); box('dosing', -.075, .075, .27, .30, -.15, .15, .008); for (const z of [-.045, .045]) box('dosing', -.015, .015, .30, .46, z - .012, z + .012, .003);
  cyl('zinc', [0, .28, 0], [0, .62, 0], .013, 10); torus('dark', [0, .475, 0], [0, 1, 0], .14, .012, 32, 8); cyl('dark', [0, .46, 0], [0, .49, 0], .03, 12);
  for (let i = 0; i < 4; i++) { const a = i * Math.PI / 2; cyl('dark', [0, .475, 0], [.14 * Math.cos(a), .475, .14 * Math.sin(a)], .008, 6); }
}
function motorised() {                                        // same valve with a grey rotary actuator on a bracket
  flange(-.056); flange(.032); bolts(-.078, .078); turn('dark', [-.03, 0, 0], [1, 0, 0], [[0, .07], [0, .148], [.06, .148], [.06, .07]], 28);
  cyl('dark', [0, .14, 0], [0, .21, 0], .034); box('zinc', -.055, .055, .205, .225, -.055, .055, .003); box('drive', -.115, .085, .225, .345, -.075, .075, .022); box('drive', -.095, .065, .345, .375, -.06, .06, .012);
  cyl('dark', [0, .375, 0], [0, .395, 0], .034, 16); box('yellow', -.026, .026, .395, .401, -.006, .006, 0); cyl('dark', [-.115, .285, 0], [-.15, .285, 0], .014, 8); cyl('dark', [-.145, .285, 0], [-.145, .335, 0], .008, 6); for (const z of [-.04, .04]) cyl('dark', [.085, .265, z], [.115, .265, z], .013, 8);
}
function threeWay() {                                         // three-way globe valve: straight through along x, third port at the bottom, tall stroke actuator on a yoke
  for (const q of [-1, 1]) inFrameIn([0, 0, 0], [q, 0, 0], () => { flange(.17); flange(.196); turn('dark', [0, 0, 0], [1, 0, 0], [[0, .16], [.08, .145], [.17, .126]], 24, true); });
  turn('dark', [0, 0, 0], [0, -1, 0], [[0, .16], [.08, .145], [.17, .126]], 24, true); turn('zinc', [0, -.17, 0], [0, -1, 0], [[0, .07], [0, .1425], [.05, .1425], [.05, .07]], 28);
  turn('dark', [0, .02, 0], [0, 1, 0], [[0, .16], [.08, .13], [.12, .11], [.12, .135], [.145, .135], [.145, .05], [.20, .04]], 24); for (let i = 0; i < 6; i++) { const t = i / 6 * 6.283; cyl('zinc', [.118 * Math.cos(t), .14, .118 * Math.sin(t)], [.118 * Math.cos(t), .182, .118 * Math.sin(t)], .011, 6); }
  for (const z of [-.05, .05]) cyl('zinc', [0, .18, z], [0, .36, z], .011, 8); cyl('zinc', [0, .2, 0], [0, .36, 0], .009, 8); box('zinc', -.04, .04, .345, .36, -.065, .065, .003);
  box('drive', -.062, .062, .36, .62, -.085, .085, .024); box('dark', -.03, .03, .42, .56, .085, .088, 0); cyl('dark', [0, .62, 0], [0, .645, 0], .045, 18);
}
function flowMeter() {
  flange(-.15); flange(.126); flange(-.176); flange(.152); bolts(-.2, -.1); bolts(.1, .2);
  turn('white', [-.126, 0, 0], [1, 0, 0], [[0, .1], [.03, .122], [.222, .122], [.252, .1]], 28);
  cyl('white', [0, .11, 0], [0, .24, 0], .03);
  turn('white', [0, .29, -.09], [0, 0, 1], [[0, 0], [0, .07], [.015, .078], [.165, .078], [.18, .07], [.18, 0]], 24);
  turn('dark', [0, .29, .0905], [0, 0, 1], [[0, .052], [.001, 0]], 24);
}
function flexible(l) {                                        // single-sphere rubber connector with zinc flanges
  const b = l - .048, q = [[0, .092], [.06, .092], [.16, .108], [.30, .134], [.5, .146], [.70, .134], [.84, .108], [.94, .092], [1, .092]];
  flange(-.026); flange(0); flange(l - .024); flange(l + .002); bolts(-.05, .05); bolts(l - .05, l + .05); turn('rubber', [.024, 0, 0], [1, 0, 0], q.map(([s, r]) => [s * b, r]), 28, true);
}
function dial(o, face) {                                      // gauge or thermometer on a short stem; o = point on the pipe skin
  const f = unit(face), c = add(o, f, .13);
  cyl('zinc', o, c, .009, 8);
  turn('dark', c, f, [[0, 0], [0, .05], [.03, .05], [.03, .044]], 20); turn('white', add(c, f, .026), f, [[0, .045], [.0005, 0]], 20);
  const [a] = basis(f), n = add(c, f, .0285); cyl('red', n, add(n, unit(add(a, [0, 1, 0], .7)), .034), .0032, 5);
}
function sensor(o, face) { const f = unit(face); cyl('zinc', o, add(o, f, .07), .011, 8); cyl('dark', add(o, f, .07), add(o, f, .15), .024, 12); }
function pressure(o, face) { const f = unit(face); cyl('zinc', o, add(o, f, .05), .012, 8); cyl('zinc', add(o, f, .05), add(o, f, .11), .022, 6); cyl('dosing', add(o, f, .11), add(o, f, .155), .018, 10); }
function thermometer(o, face) {                               // brass industrial thermometer: well, nut and a slim case with a white scale
  inFrame(o, face, Math.abs(face[1]) > .7 ? [1, 0, 0] : [0, 1, 0], () => { cyl('brass', [0, 0, 0], [.03, 0, 0], .010, 8); cyl('brass', [.03, 0, 0], [.055, 0, 0], .019, 6); box('brass', .055, .27, -.021, .021, -.014, .014, .005);
    for (const q of [-1, 1]) { const z = (u, w) => q > 0 ? [u, w] : [-w, -u]; box('white', .072, .256, -.014, .014, ...z(.0140, .0157), 0); box('waterS', .075, .165, -.003, .003, ...z(.0157, .0165), 0); } });
}
function flowSwitch(o) { cyl('zinc', o, add(o, [0, .06, 0]), .022, 10); box('redbox', o[0] - .05, o[0] + .05, o[1] + .055, o[1] + .13, o[2] - .08, o[2] + .08, .008); }
function check() {                                            // check valve: round body with a bolted cover
  flange(-.2); flange(.176); bolts(-.222, -.155); bolts(.155, .222);
  turn('dark', [-.176, 0, 0], [1, 0, 0], [[0, .125], [.06, .128], [.176, .168], [.292, .128], [.352, .125]], 24, true);
  cyl('dark', [0, .1, 0], [0, .19, 0], .105, 20); cyl('zinc', [0, .19, 0], [0, .212, 0], .128, 20);
  for (let i = 0; i < 6; i++) { const t = i / 6 * 6.283; cyl('zinc', [.108 * Math.cos(t), .205, .108 * Math.sin(t)], [.108 * Math.cos(t), .23, .108 * Math.sin(t)], .012, 6); }
}
function strainer() {                                         // Y strainer: the leg leans down the flow (+x)
  flange(-.17); flange(.146); bolts(-.192, -.125); bolts(.125, .192); turn('dark', [-.146, 0, 0], [1, 0, 0], [[0, .125], [.05, .128], [.24, .128], [.292, .125]], 24, true);
  cyl('dark', [-.04, 0, 0], [.115, .19, 0], .085, 20); cyl('zinc', [.115, .19, 0], [.131, .21, 0], .118, 20); cyl('zinc', [.131, .21, 0], [.145, .227, 0], .03, 6);
}
function flotrex() {                                          // angle valve after a pump, in place of the elbow: water in along x from the pump, out at the top; bonnet and handwheel point away from the pump
  cyl('dosing', [.17, 0, 0], [-.13, 0, 0], .146, 28); cyl('dosing', [0, 0, 0], [0, .17, 0], .146, 28); turn('dosing', [0, 0, 0], [0, -1, 0], [[0, .146], [.06, .134], [.11, .10], [.14, .05], [.146, 0]], 28, true);
  for (const [a, b] of [[[.17, 0, 0], [.194, 0, 0]], [[.196, 0, 0], [.22, 0, 0]], [[0, .17, 0], [0, .194, 0]], [[0, .196, 0], [0, .22, 0]]]) cyl('zinc', a, b, .164, 28);
  for (let i = 0; i < 8; i++) { const t = (i + .5) / 8 * 6.283, c = .15 * Math.cos(t), d = .15 * Math.sin(t); cyl('zinc', [.155, c, d], [.235, c, d], .012, 6); cyl('zinc', [c, .155, d], [c, .235, d], .012, 6); cyl('zinc', [-.165, c * .95, d * .95], [-.12, c * .95, d * .95], .011, 6); }
  cyl('dosing', [-.13, 0, 0], [-.155, 0, 0], .162, 28); turn('dosing', [-.155, 0, 0], [-1, 0, 0], [[0, .10], [.05, .075], [.10, .045], [.12, .04], [.12, 0]], 24, true); cyl('zinc', [-.27, 0, 0], [-.36, 0, 0], .014, 10);
  torus('dark', [-.345, 0, 0], [1, 0, 0], .085, .011, 26, 8); for (const [y, z] of [[.085, 0], [0, .085]]) cyl('dark', [-.345, -y, -z], [-.345, y, z], .008, 6);
}
function guide(foot) {                                        // suction guide: the elbow before a pump, with a cover and a foot. x to the pump, y up
  cyl('dark', [0, -.15, 0], [0, .17, 0], .160, 24); cyl('zinc', [0, .17, 0], [0, .194, 0], .163, 24); cyl('dark', [-.16, 0, 0], [.17, 0, 0], .150, 24); cyl('zinc', [.17, 0, 0], [.194, 0, 0], .163, 24);
  cyl('zinc', [-.19, 0, 0], [-.16, 0, 0], .168, 24); for (let i = 0; i < 6; i++) { const t = i / 6 * 6.283; cyl('zinc', [-.205, .14 * Math.cos(t), .14 * Math.sin(t)], [-.19, .14 * Math.cos(t), .14 * Math.sin(t)], .013, 6); }
  cyl('zinc', [0, -foot, 0], [0, -.15, 0], .045, 12); box('zinc', -.09, .09, -foot, -foot + .012, -.09, .09, .003);
}
function ball(r) {                                            // bronze gate valve with a small handwheel on a DN50 line
  cyl('brass', [-.08, 0, 0], [-.05, 0, 0], r * 1.5, 6); cyl('brass', [.05, 0, 0], [.08, 0, 0], r * 1.5, 6); cyl('brass', [-.05, 0, 0], [.05, 0, 0], r * 1.3, 14); cyl('brass', [0, 0, 0], [0, r + .04, 0], r * .95, 14, r * .75); cyl('brass', [0, r + .04, 0], [0, r + .062, 0], r * .8, 6); cyl('brass', [0, r + .062, 0], [0, r + .135, 0], .009, 8);
  torus('dark', [0, r + .118, 0], [0, 1, 0], .05, .007, 20, 6); for (const [x, z] of [[.05, 0], [0, .05]]) cyl('dark', [-x, r + .118, -z], [x, r + .118, z], .005, 6);
}
function smallMeter(r) {                                      // flow meter on a DN50 line
  cyl('zinc', [-.085, 0, 0], [.085, 0, 0], r * 1.4, 12); cyl('white', [-.055, 0, 0], [.055, 0, 0], r * 1.8, 16); cyl('white', [0, r, 0], [0, r + .07, 0], .022, 10); cyl('white', [0, r + .07, 0], [0, r + .13, 0], .058, 18); cyl('dark', [0, r + .13, 0], [0, r + .132, 0], .046, 18);
}
function drain(P) {                                           // small valve under the low elbow
  cyl('zinc', P, add(P, [0, -.09, 0]), .017, 8); box('zinc', P[0] - .024, P[0] + .024, P[1] - .15, P[1] - .085, P[2] - .024, P[2] + .024, .006);
  box('red', P[0] - .008, P[0] + .10, P[1] - .112, P[1] - .10, P[2] - .009, P[2] + .009, .002); cyl('zinc', add(P, [0, -.15, 0]), add(P, [0, -.20, 0]), .014, 8);
}

/* handrail: 1.1 m high, two lower rails, posts every 1.5 m */
function handrail(p, y0 = DECK, y1 = DECK, posts = true) {
  for (let i = 0; i < p.length - 1; i++) {
    const [a, b] = [p[i], p[i + 1]], l = Math.hypot(b[0] - a[0], b[1] - a[1]), n = Math.max(1, Math.round(l / 1.5));
    for (const [h, r] of [[1.1, .024], [.74, .014], [.38, .014]]) cyl('rail', [a[0], y0 + h, a[1]], [b[0], y1 + h, b[1]], r, h > 1 ? 8 : 6);
    if (posts) for (let k = i ? 1 : 0; k <= n; k++) { const t = k / n, x = a[0] + (b[0] - a[0]) * t, z = a[1] + (b[1] - a[1]) * t, y = y0 + (y1 - y0) * t; cyl('rail', [x, y, z], [x, y + 1.1, z], .022, 8); box('steel', x - .045, x + .045, y, y + .01, z - .045, z + .045, .002); }
    turn('rail', [b[0], y1 + 1.076, b[1]], [0, 1, 0], [[0, 0], [.008, .017], [.024, .024], [.04, .017], [.048, 0]], 8, true);
  }
}

/* ---------------------------------------------------------------- chiller */
for (const x of [1.387, 4.023, 6.574, 9.312, 12.146]) for (const z of [-1.1, 1.1]) {      // 10 vibration isolators
  box('dark', x - .09, x + .09, DECK, DECK + .014, z - .06, z + .06, .003); box('dark', x - .06, x + .06, BASE - .02, BASE, z - .05, z + .05, .003);
  for (const s of [-.035, .035]) cyl('spring', [x + s, DECK + .014, z], [x + s, BASE - .02, z], .025, 12);
}
for (const s of [-1, 1]) {
  const o = s > 0 ? HW : -HW, i = o - s * .07, za = Math.min(o, i), zb = Math.max(o, i);
  box('panel', 0, LB, BASE, SILL, za, zb, .01);                                               // base rail
  box('panel', .0, LB, RAIL0, RAIL1, za + (s > 0 ? .01 : 0), zb - (s > 0 ? 0 : .01), .008);   // rail under the coils
  for (const [a, b, t] of [[0, .15, TOP], [1.9, 2.1, RAIL0], [4.42, 4.62, RAIL0], [8.6, 8.8, RAIL0], [12.75, LB, TOP]]) box('panel', a, b, SILL - .01, t, za, zb, .008);
  for (const x of [3.59, 7.40, 9.30, 12.48]) {                                                // lifting plates
    const z0 = o, z1 = o + s * .02; box('panel', x - .155, x + .155, BASE - .01, BASE + .28, Math.min(z0, z1), Math.max(z0, z1), .012);
    for (const dx of [-.09, .09]) turn('dark', [x + dx, BASE + .22, z1], [0, 0, s], [[.0012, .016], [.0013, 0]], 12);
  }
}
for (let k = 0; k <= 10; k++) box('panel', .02 + k * 1.27, .09 + k * 1.27, BASE + .02, SILL - .02, -HW + .06, HW - .06, .004);
for (const x of [.03, LB - .1]) { box('panel', x, x + .07, RAIL0, RAIL1, -HW + .06, HW - .06, .006); box('panel', x, x + .07, TOP - .09, TOP, -HW + .06, HW - .06, .006); }

/* ten V-shaped coil modules with their end plates and the fan deck */
const vT = TOP - .045, vB = RAIL1 + .012;
for (let i = 0; i < 10; i++) {
  const x = fanX(i), a = .597, b = .165;
  for (const s of [-1, 1]) {
    const z = s * (HW - .012), uv = [[.5 - a / 1.27, 1], [.5 + a / 1.27, 1], [.5 + b / 1.27, 0], [.5 - b / 1.27, 0]];
    quad('plate', [x - a, vT, z], [x + a, vT, z], [x + b, vB, z], [x - b, vB, z], [0, 0, s], uv);
    for (const q of [-1, 1]) {                                                                // folded edge of the plate
      const n = unit([q * (vT - vB), -(a - b), 0]);
      quad('panel', [x + q * a, vT, z], [x + q * b, vB, z], [x + q * b, vB, z - s * .05], [x + q * a, vT, z - s * .05], n);
    }
  }
  for (const q of [-1, 1]) {                                                                  // the two coils of the V
    const n = unit([q * (vT - vB), -(a - b), 0]), t = .012, P = (u, z) => [x + q * (u ? a - .02 : b - .02) + n[0] * t, (u ? vT : vB) + n[1] * t, z];
    quad('coil', P(1, -HW + .06), P(0, -HW + .06), P(0, HW - .06), P(1, HW - .06), n, [[0, 1.4], [0, 0], [2.2, 0], [2.2, 1.4]]);
    for (const z of [-HW + .09, HW - .09]) cyl('dark', add(P(0, z), n, .02), add(P(1, z), n, .02), .02, 8);  // coil headers
  }
  box('panel', x - .632, x + .632, TOP - .045, TOP, -HW, HW, .008);
}
box('panel', .0, .10, TOP - .045, TOP, -HW, HW, .006); box('panel', 12.78, LB, TOP - .045, TOP, -HW, HW, .006);
quad('inside', [.16, RAIL1 - .02, -HW + .07], [12.74, RAIL1 - .02, -HW + .07], [12.74, RAIL1 - .02, HW - .07], [.16, RAIL1 - .02, HW - .07], [0, 1, 0]);

/* evaporator: long insulated drum near the far side, its two water pipes come out on the pipe side */
const EY = CONN, EZ = -.628;
turn('rubber', [2.525, EY, EZ], [1, 0, 0], [[-.11, 0], [-.10, .12], [-.05, .26], [0, .30], [0, .343], [.1, .343], [.1, .305], [3.95, .305], [3.95, .343], [4.05, .343], [4.05, .30], [4.10, .26], [4.15, .12], [4.16, 0]], 36);
for (const x of [SX, RX]) { cyl('rubber', [x, CONN, EZ + .25], [x, CONN, HW - .02], .108, 24); torus('dark', [x, CONN, HW - .32], [0, 0, 1], .112, .012, 24, 6); }
for (const x of [3.3, 5.8]) box('dark', x - .06, x + .06, SILL - .02, EY - .28, EZ - .22, EZ + .22);
cyl('rubber', [6.6, EY + .02, EZ], [7.3, EY + .02, EZ], .1, 20); cyl('rubber', [1.0, 1.55, EZ], [1.75, 1.55, EZ], .075, 18); cyl('copper', [1.75, 1.55, EZ], [2.45, 1.55, EZ], .027, 10);
cyl('copper', [1.07, 1.55, EZ], [1.07, 1.93, EZ], .021, 10); cyl('copper', [.3, 1.93, EZ], [9.7, 1.93, EZ], .021, 10); cyl('rubber', [.3, 1.90, .62], [9.7, 1.90, .62], .055, 14); cyl('copper', [.3, 1.92, .80], [9.7, 1.92, .80], .024, 10);

/* compressors: two closed boxes with removable doors */
for (const [a, b, n] of [[7.23, 8.56, 2], [9.0, 12.62, 3]]) {
  box('panel', a, b, SILL, RAIL0 - .012, -HW + .09, HW - .075, .01);
  for (let i = 0; i < n; i++) {
    const w = (b - a) / n, x = a + w * i;
    box('panel', x + .012, x + w - .012, SILL + .02, RAIL0 - .035, HW - .08, HW - .058, .006);
    box('dark', x + w / 2 - .075, x + w / 2 + .075, 1.60, 1.625, HW - .058, HW - .028, .008);
  }
}

/* electrical panel */
const EX = 13.40;
box('panel', LB, EX - .03, BASE, BASE + 2.69, -1.10, 1.10, .012);
for (const s of [-1, 1]) box('panel', EX - .03, EX, BASE + .10, BASE + 2.64, s < 0 ? -1.085 : .006, s < 0 ? -.006 : 1.085, .012);
box('panel', LB - .04, LEN, BASE + 2.69, BASE + 2.735, -1.13, 1.13, .012);
box('dark', EX, EX + .03, 2.36, 2.56, -.03, .03, .008);                                       // handle
box('panel', EX, EX + .05, 2.30, 2.70, .30, .72, .01); quad('screen', [EX + .0505, 2.42, .61], [EX + .0505, 2.42, .41], [EX + .0505, 2.60, .41], [EX + .0505, 2.60, .61], [1, 0, 0], [[0, 0], [1, 0], [1, 1], [0, 1]]);
for (const y of [1.36, 1.64]) for (let k = 0; k < 7; k++) box('dark', 13.02, 13.24, y + k * .03, y + .013 + k * .03, 1.10, 1.108, 0);
for (const x of [13.0, 13.28]) for (const z of [-.75, .75]) torus('zinc', [x, BASE + 2.775, z], [1, 0, 0], .032, .009, 16, 6);
quad('tag', [EX + .003, 2.02, .90], [EX + .003, 2.02, .20], [EX + .003, 2.155, .20], [EX + .003, 2.155, .90], [1, 0, 0], [[0, 0], [1, 0], [1, 1], [0, 1]]);

for (const x of [SX, RX]) { inFrame([x, CONN, HW + .045], [0, 0, 1], [0, 1, 0], () => flexible(.25)); cyl('zinc', [x, CONN, HW + .30], [x, CONN, ZC], .087, 24); }

/* one fan, drawn at the origin; copies are placed later */
turn('fanNeck', [0, 0, 0], [0, 1, 0], [[0, .585], [.012, .545], [.05, .515], [.18, .50]], 36, true);
turn('fanRing', [0, .165, 0], [0, 1, 0], [[0, .502], [0, .525], [.165, .525], [.185, .515], [.19, .50], [.182, .488], [.10, .478], [0, .474], [-.12, .474]], 40);
turn('fanWell', [0, .03, 0], [0, 1, 0], [[0, 0], [0, .49]].reverse(), 30);
turn('fanHub', [0, .06, 0], [0, 1, 0], [[0, .13], [.215, .13], [.235, .115], [.236, 0]], 24);
for (let bl = 0; bl < 5; bl++) {
  const P = (q, w) => { const r = .115 + .35 * q, t = bl / 5 * 2 * Math.PI + .62 * q * q + w * (1.02 - .22 * q); return [r * Math.cos(t), .21 - (.115 - .045 * q) * w - .012 * Math.sin(Math.PI * w), r * Math.sin(t)]; };
  const N = (q, w) => { const h = .01, n = unit(cross(add(P(q, w + h), P(q, w - h), -1), add(P(q + h, w), P(q - h, w), -1))); return n[1] < 0 ? mul(n, -1) : n; };
  for (let i = 0; i < 7; i++) for (let j = 0; j < 5; j++) { const c = [[i / 7, j / 5], [(i + 1) / 7, j / 5], [(i + 1) / 7, (j + 1) / 5], [i / 7, (j + 1) / 5]]; quad('blade', ...c.map(a => P(...a)), c.map(a => N(...a))); }
}

const chBins = bins; bins = {};

/* =============================================================== the roof */
const DECKS = [[-24.23, 11.07, -21.92, 18.07], [-21.92, 11.07, -16.19, 13.07], [-19.72, 13.07, -16.19, 18.04], [-16.19, 14.6, -8.62, 17.21], [-18.75, 18.04, -16.7, 43.65], [-22.18, 25.97, -18.75, 33.94], [-22.18, 41.1, -18.75, 43.65], [-16.7, 28.56, -15.2, 29.87],
  [21.98, 11.12, 24.26, 17.99], [16.21, 11.12, 21.98, 13.19], [16.35, 13.19, 19.47, 17.99], [8.97, 14.49, 16.35, 17.16], [17.71, 17.99, 19.47, 26.09], [21.98, 17.99, 23.46, 43.52], [17.71, 26.09, 21.98, 32.59], [19.5, 40.17, 21.98, 43.52]];
const onDeck = (x, z) => DECKS.some(d => x > d[0] - .06 && x < d[2] + .06 && z > d[1] - .06 && z < d[3] + .06);

/* slab with its two courtyards, parapet round it */
for (const [x0, x1, z0, z1] of [[-25.69, -13.07, 9.63, 45.54], [13.1, 25.75, 9.63, 45.54], [-13.07, -8.42, 10.29, 44.88], [8.42, 13.1, 10.29, 44.88], [-8.42, 8.42, 15.39, 35.38]]) box('roof', x0, x1, -.5, 0, z0, z1, 0);
{
  const P = [[-25.69, 9.63], [-13.07, 9.63], [-13.07, 10.29], [-8.27, 10.29], [-8.27, 15.79], [8.34, 15.79], [8.34, 10.29], [13.1, 10.29], [13.1, 9.63], [25.75, 9.63], [25.75, 45.54], [13.1, 45.54], [13.1, 44.88], [8.34, 44.88], [8.34, 34.98], [-8.55, 34.98], [-8.55, 44.88], [-13.07, 44.88], [-13.07, 45.54], [-25.69, 45.54]];
  P.forEach((a, i) => { const b = P[(i + 1) % P.length], x0 = Math.min(a[0], b[0]), x1 = Math.max(a[0], b[0]), z0 = Math.min(a[1], b[1]), z1 = Math.max(a[1], b[1]); box('wall', x0 - .12, x1 + .12, -.5, .95, z0 - .12, z1 + .12, 0); box('wallTop', x0 - .16, x1 + .16, .95, 1.0, z0 - .16, z1 + .16, .01); });
}

/* building block between the two sides, with three double doors */
box('wall', -16.53, 16.5, 0, BLOCK - .12, 17.3, 27.51, .02); box('wallTop', -16.58, 16.55, BLOCK - .12, BLOCK, 17.25, 27.56, .02);
for (const x of [-13.3, 4.6, 11.87]) for (const k of [0, 1]) { const a = x + .35 + k * 1.44; box('door', a, a + 1.42, .03, 2.4, 27.5, 27.56, .01); box('zinc', a + (k ? .1 : 1.22), a + (k ? .2 : 1.32), 1.05, 1.1, 27.56, 27.61, .005); }

/* steel: beams on short columns, grating on top */
const beam = (a, b, d = .45, w = .2) => { const l = Math.hypot(b[0] - a[0], b[1] - a[1]), t = DECK - .03; inFrame([a[0], 0, a[1]], [b[0] - a[0], 0, b[1] - a[1]], [0, 1, 0], () => { box('steel', 0, l, t - .015, t, -w / 2, w / 2, 0); box('steel', 0, l, t - d, t - d + .015, -w / 2, w / 2, 0); box('steel', 0, l, t - d, t, -.005, .005, 0); }); };
const LONG = [[-21.87, 11.17, 43.55], [-19.66, 11.17, 43.55], [-18.67, 18.1, 43.55], [-16.8, 11.17, 43.55], [19.7, 11.22, 43.42], [21.9, 11.22, 43.42], [23.36, 18, 43.42], [17.88, 11.22, 32.5]], ACROSS = [[11.17, -24.23, -16.19], [18.0, -24.23, -16.7], [27.2, -24.2, -16.7], [36.55, -24.2, -16.7], [43.55, -24.2, -16.7], [11.22, 16.21, 24.26], [18.0, 17.71, 24.26], [27.36, 17.71, 24.4], [36.55, 19.6, 24.4], [43.42, 19.5, 24.4]];
for (const [x, z0, z1] of LONG) beam([x, z0], [x, z1]); for (const [z, x0, x1] of ACROSS) beam([x0, z], [x1, z]);
for (const [x0, x1, z0, z1] of [[-16.19, -8.7, 14.7, 17.1], [9.07, 16.35, 14.6, 17.06]]) { for (const z of [z0, (z0 + z1) / 2, z1]) beam([x0, z], [x1, z], .24, .2); for (const x of [x0 + .1, (x0 + x1) / 2, x1 - .1]) beam([x, z0], [x, z1], .24, .2); }
const stub = (x, z, h = .48) => { box('conc', x - .2, x + .2, 0, .1, z - .2, z + .2, .01); box('steel', x - .1, x + .1, .1, DECK - h, z - .1, z - .086, 0); box('steel', x - .1, x + .1, .1, DECK - h, z + .086, z + .1, 0); box('steel', x - .005, x + .005, .1, DECK - h, z - .09, z + .09, 0); };
for (const [x, z0, z1] of LONG) for (let z = z0 + .15; z < z1; z += (z1 - z0 - .3) / Math.round((z1 - z0) / 4.6)) stub(x, z);
for (const [z, x0, x1] of ACROSS) stub(x0 < 0 ? x0 + .15 : x1 - .15, z);
for (const [x0, x1, z0, z1] of [[-16.19, -8.7, 14.7, 17.1], [9.07, 16.35, 14.6, 17.06]]) for (const x of [x0 + .1, (x0 + x1) / 2, x1 - .1]) for (const z of [z0 + .1, z1 - .1]) stub(x, z, .27);
for (const [x0, z0, x1, z1] of DECKS) { box('grate', x0, x1, DECK - .03, DECK, z0, z1, 0); for (const [a, b] of [[[x0, z0], [x1, z0]], [[x1, z0], [x1, z1]], [[x1, z1], [x0, z1]], [[x0, z1], [x0, z0]]]) { const l = Math.hypot(b[0] - a[0], b[1] - a[1]); inFrame([a[0], 0, a[1]], [b[0] - a[0], 0, b[1] - a[1]], [0, 1, 0], () => box('steel', 0, l, DECK - .19, DECK - .004, .004, .016, 0)); } }

/* steel checker plate under the chillers and the tanks */
for (const [x0, z0, x1, z1] of [[-21.98, 13.07, -19.52, 25.97], [19.58, 13.19, 22.04, 26.09], [-22.0, 33.94, -19.5, 41.1], [19.49, 32.59, 21.99, 40.17]]) box('checker', x0, x1, DECK - .03, DECK + .005, z0, z1, 0);

/* handrails and the four stairs, six steps each */
for (const p of [[[-24.2, 18.04], [-21.95, 18.04]], [[-16.22, 11.12], [-16.22, 13.6], [-15, 13.6]], [[-14.9, 14.63], [-8.66, 14.63], [-8.66, 17.16]], [[-19.55, 18.07], [-18.72, 18.07], [-18.72, 25.94], [-19.5, 25.94]], [[-22.14, 26.02], [-22.14, 33.9]], [[-22.14, 41.14], [-22.14, 43.6]], [[-19.65, 33.9], [-18.7, 33.9], [-18.7, 41.14], [-19.65, 41.14]], [[-16.74, 31.72], [-16.74, 43.6]], [[-16.68, 27.56], [-16.68, 28.6], [-15.24, 28.6], [-15.24, 29.85]],
  [[16.25, 11.17], [16.25, 13.62], [15.17, 13.62]], [[15.05, 14.53], [9.01, 14.53], [9.01, 17.12]], [[16.58, 17.95], [17.75, 17.95], [17.75, 32.55]], [[22.02, 17.95], [23.42, 17.95]], [[19.27, 32.54], [22.02, 32.54], [22.02, 40.21], [19.54, 40.21], [19.54, 43.48]]]) handrail(p);
for (const [x0, x1, z0, z1] of [[-16.19, -14.98, 13.58, 14.6], [15.15, 16.38, 13.6, 14.49]]) { box('grate', x0, x1, DECK - .03, DECK, z0, z1, 0); for (const x of [x0 + .1, x1 - .1]) stub(x, z0 + .15, .06); }
const stairs = (x, z, dx, dz, w) => inFrame([x, 0, z], [dx, 0, dz], [0, 1, 0], () => {
  const go = .3, rise = DECK / 6, s = rise / go;
  for (const q of [-w / 2, w / 2]) {
    const P = [[0, DECK + .02], [1.84, .10], [1.84, 0], [1.4, 0], [0, .62]];
    for (const o of [-.01, .01]) { const V = P.map(([a, b]) => [a, b, q + o]), N = [0, 0, Math.sign(o)]; quad('steel', V[0], V[1], V[2], V[3], N); quad('steel', V[0], V[3], V[4], V[4], N); }
    quad('steel', [0, P[0][1], q - .03], [1.84, .10, q - .03], [1.84, .10, q + .03], [0, P[0][1], q + .03], unit([s, 1, 0]));
    handrail([[0, q], [1.84, q]], DECK, DECK - 1.84 * s, false); cyl('rail', [1.84, 0, q], [1.84, 1.1, q], .022, 8); cyl('rail', [.02, DECK - .1, q], [.02, DECK + 1.1, q], .022, 8);
  }
  for (let i = 1; i < 6; i++) { box('grate', go * (i - 1), go * i + .02, DECK - rise * i - .03, DECK - rise * i, -w / 2, w / 2, 0); box('yellow', go * i - .03, go * i + .025, DECK - rise * i - .032, DECK - rise * i + .003, -w / 2, w / 2, 0); }
  box('yellow', -.05, .01, DECK - .032, DECK + .004, -w / 2, w / 2, 0);
});
stairs(-14.98, 14.08, 1, 0, .96); stairs(-15.95, 29.87, 0, 1, 1.5); stairs(15.15, 14.06, -1, 0, .9); stairs(18.46, 32.59, 0, 1, 1.5);

/* breaker boxes and VRV panels at the north end */
for (const [x, z] of [[-23.27, 11.31], [-18.7, 11.31], [19.16, 11.39], [23.11, 11.39]]) { box('breaker', x - .5, x + .5, DECK + .05, DECK + 1.45, z - .2, z + .2, .012); box('dark', x + .36, x + .39, 1.55, 1.75, z + .2, z + .23, .004); for (const s of [-.42, .42]) box('steel', x + s - .035, x + s + .035, DECK, DECK + 1.5, z - .27, z - .2, 0); }
for (const x of [-14.9, 14.95]) { box('breaker', x - .5, x + .5, .8, 2.2, 10.95, 11.25, .012); for (const s of [-.45, .45]) box('steel', x + s - .035, x + s + .035, 0, 2.25, 10.88, 10.95, 0); }

/* ---- places on the pipe drawing: side a or b, two numbers read from the sheet, and the level */
const a = (x, z, y = HIGH) => [(x - 1590) * .016933 + .14, y, 11.27 + z * .016933], b = (x, z, y = HIGH) => [(x + 460) * .016933 - .17, y, 11.44 + z * .016933];

/* thermal storage tanks */
const TANKS = [{ x: -20.75, z: 37.25 }, { x: 20.74, z: 37.43 }];
for (const t of TANKS) {
  const Y = 2.05, R = 1.05, H = 3.88, n = 8, cap = [...Array(n + 1)].map((_, i) => { const u = i / n * Math.PI / 2; return [.40 * Math.sin(u), R * Math.cos(u)]; });
  turn('tank', [t.x, Y, t.z], [0, 0, 1], [...cap.map(([s, r]) => [-H - s, r]).reverse(), ...cap.map(([s, r]) => [H + s, r])], 48, true);
  for (let i = 0; i < 4; i++) { const z = t.z - 3 + i * 2; turn('zinc', [t.x, Y, z - .05], [0, 0, 1], [[0, R], [0, R + .012], [.1, R + .012], [.1, R]], 48); box('steel', t.x - .95, t.x + .95, DECK - .03, DECK + .12, z - .1, z + .1, .004); for (const s of [-.75, .75]) box('steel', t.x + s - .07, t.x + s + .07, DECK + .1, 1.42, z - .09, z + .09, .004); box('steel', t.x - .5, t.x + .5, DECK + .1, 1.03, z - .09, z + .09, .004); }
  for (const z of [-2.2, 2.2]) for (const e of [-.012, .012]) box('zinc', t.x - .07, t.x + .07, Y + R - .02, Y + R + .13, t.z + z + e * 3 - .008, t.z + z + e * 3 + .008, .003);       // lifting lugs
  const top = Y + R; cyl('zinc', [t.x, top - .02, t.z - 1], [t.x, top + .10, t.z - 1], .035, 14); cyl('brass', [t.x, top + .10, t.z - 1], [t.x, top + .22, t.z - 1], .032, 14); cyl('brass', [t.x, top + .22, t.z - 1], [t.x, top + .26, t.z - 1], .018, 10);                    // air vent
  cyl('zinc', [t.x, top - .02, t.z - .4], [t.x, top + .10, t.z - .4], .03, 14); cyl('brass', [t.x, top + .10, t.z - .4], [t.x, top + .28, t.z - .4], .028, 12); cyl('brass', [t.x, top + .14, t.z - .4], [t.x + .10, top + .14, t.z - .4], .02, 10);                      // safety valve
  dial([t.x + .1, top - .01, t.z + 1.4], [0, 1, .2]); cyl('zinc', [t.x, Y, t.z - 4.24], [t.x, Y, t.z - 4.33], .27, 32); cyl('zinc', [t.x, Y, t.z - 4.33], [t.x, Y, t.z - 4.37], .33, 32); for (let q = 0; q < 12; q++) { const a = q / 12 * 6.283; cyl('zinc', [t.x + .295 * Math.cos(a), Y + .295 * Math.sin(a), t.z - 4.32], [t.x + .295 * Math.cos(a), Y + .295 * Math.sin(a), t.z - 4.40], .014, 6); }   // manhole
  for (const y of [2.32, 1.72]) inFrame([t.x, y, t.z + 4.33], [0, 0, 1], [0, 1, 0], () => { flange(0); flange(.026); bolts(-.03, .08); });
}

/* pumps: vertical in-line, split-coupled, with the drive built on the motor and DN80 flanges */
function pumpSet(x, z) {
  const Y = (h, r, h2, r2 = r, m = 'pump', n = 26) => cyl(m, [x, PY + h, z], [x, PY + h2, z], r, n, r2);
  Y(-.42, .15, -.39, .15); Y(-.39, .07, -.10, .11); turn('pump', [x, PY - .13, z], [0, 1, 0], [[0, .10], [.03, .17], [.08, .205], [.17, .205], [.22, .18], [.24, .12]], 32, true);
  for (const e of [-1, 1]) { turn('pump', [x + e * .10, PY, z], [e, 0, 0], [[0, .105], [.08, .085], [.15, .07], [.205, .062]], 24, true); cyl('pump', [x + e * .285, PY, z], [x + e * .305, PY, z], .1, 28); cyl('zinc', [x + e * .307, PY, z], [x + e * .327, PY, z], .1, 28); for (let k = 0; k < 8; k++) { const t = (k + .5) / 8 * 6.283; cyl('zinc', [x + e * .27, PY + .08 * Math.cos(t), z + .08 * Math.sin(t)], [x + e * .345, PY + .08 * Math.cos(t), z + .08 * Math.sin(t)], .009, 6); } }
  Y(.10, .165, .13); for (let k = 0; k < 8; k++) { const t = (k + .5) / 8 * 6.283; cyl('zinc', [x + .145 * Math.cos(t), PY + .13, z + .145 * Math.sin(t)], [x + .145 * Math.cos(t), PY + .15, z + .145 * Math.sin(t)], .011, 6); }
  for (const e of [-1, 1]) box('pump', x + e * .125 - .022, x + e * .125 + .022, PY + .13, PY + .36, z - .075, z + .075, .006); Y(.13, .05, .19, .035, 'zinc', 16); Y(.19, .055, .30, .055, 'zinc', 18); Y(.30, .025, .36, .025, 'zinc', 12);
  Y(.36, .165, .385); Y(.385, .135, .72, .135, 'casting'); for (let k = 0; k < 24; k++) { const t = k / 24 * 6.283; inFrame([x, PY + .395, z], [Math.cos(t), 0, Math.sin(t)], [0, 1, 0], () => box('casting', .13, .158, 0, .31, -.004, .004, 0)); }
  Y(.72, .16, .735, .16, 'casting'); box('casting', x - .165, x + .165, PY + .735, PY + .95, z - .15, z + .17, .03); box('dark', x - .12, x + .12, PY + .775, PY + .915, z + .17, z + .176, .002); box('screen', x - .085, x + .085, PY + .80, PY + .895, z + .176, z + .178, 0); for (const e of [-.09, 0, .09]) cyl('dark', [x + e, PY + .80, z - .15], [x + e, PY + .80, z - .19], .018, 10);
}

const PUMPS = [[a(333, 1015), a(387, 1015), a(273, 1015)], [a(333, 1087), a(387, 1087), a(273, 1087)], [b(757, 1083), b(699, 1083), b(810, 1083)], [b(757, 1152), b(699, 1152), b(810, 1152)]], PY = 1.42;
const pumpTag = c => { const k = PUMPS.findIndex(p => p[0] === c); return `CHWP-WC-0${k < 2 ? 1 : 2}${'AB'[k % 2]}`; };
for (const [c, i, o] of PUMPS) {
  const [x, , z] = c; box('conc', x - .24, x + .24, DECK, DECK + .1, z - .24, z + .24, .01); pumpSet(x, z);
  inLayer('c~', () => { for (const q of [i, o]) {              // DN80 pieces next to the pump, then a reducer up to the DN150 riser
    const e = Math.sign(q[0] - x); inFrame([x + e * .329, PY, z], [e, 0, 0], [0, 1, 0], () => flexible(.2), .70); pipe('red', [[x + e * .49, PY, z], [q[0] - e * .13, PY, z]], .072, { seg: 18 });
    turn('red', [q[0], PY + .13, z], [0, 1, 0], [[0, .072], [.03, .074], [.15, PR], [.17, PR]], 24, true); clad('red', pumpTag(c), q === i ? [q, [q[0], PY + .29, z]] : [[q[0], PY + .29, z], q]);
  } });
  inLayer('p~', () => { cyl('steel', [x, DECK + .1, z], [x, PY - .42, z], .05, 12); cyl('steel', [x, DECK + .1, z], [x, DECK + .12, z], .12, 16); });      // without its pipes the pump stands on a foot
}

/* chilled water, side A */
LAYER = 'c~';
const blue = (p, way) => clad('blue', way, p), red = (p, way) => clad('red', way, p), calm = (m, p, R, way = '') => clad(m, way, p, R);
const out = (c, z) => [c.x + z, CONN, 0], cs = CH.map(c => [c.x + ZC, CONN, c.z - SX]), cr = CH.map(c => [c.x + ZC, CONN, c.z - RX]);
const at = (p, y) => [p[0], y, p[2]], to = (p, q) => [q[0], p[1], p[2]];                      // same place, other level; same line, other x
for (const [i, s, r] of [[0, a(489, 706), a(522, 503)], [1, b(892, 706), b(927, 503)]]) { collar('blue', add(cs[i], [-.045, 0, 0]), [1, 0, 0]); collar('red', add(cr[i], [-.045, 0, 0]), [1, 0, 0]); s[2] = cs[i][2]; r[2] = cr[i][2];
  blue([cs[i], at(s, CONN), s, ...(i ? [b(892, 1403)] : [a(489, 925), a(489, 950, JUMP), a(489, 1002, JUMP), a(489, 1027), a(489, 1445)])], [[`IV-RF-${i + 1}-CHWS-01`, i ? b(892, 978) : a(489, 911)], [`TES-WC-0${i + 1}`]]);
  red([...(i ? [b(810, 1152), b(810, 1040), b(810, 1015, JUMP), b(927, 1015, JUMP), b(927, 990), b(927, 940)] : [a(273, 1087), a(273, 960), a(522, 960)]), r, at(r, CONN), cr[i]], [[`CHWP-WC-0${i + 1}B`, i ? b(810, 1083) : a(273, 1015)], [`CHWP-WC-0${i + 1}A CHWP-WC-0${i + 1}B`]]);
  for (const p of [s, r]) { drain([p[0], CONN - PR, p[2]]); } }
blue([a(489, 911), a(489, 911, 3.72), a(581, 911, 3.72)], 'MV-RF-1-CHWS-01');
blue([a(581, 1520), a(581, 1188), a(581, 1155, WAY3), a(581, 1071, WAY3), a(581, 1038), a(581, 911), a(581, 911, OVER), a(1590, 911, OVER), b(-330, 901, OVER), b(435, 901, OVER), b(435, 805, OVER), b(538, 805, OVER), b(538, 805)],
  [['TES-WC-01', a(581, 1113, WAY3)], ['', a(581, 911, 3.72)], ['IV-RF-1-CHWS-06', a(659, 911, OVER)], ['IV-RF-1-CHWS-07']]);           // the last stretch is the link between the two sides
blue([a(659, 911, OVER), a(659, 911, TOPP), a(659, 788, TOPP), a(587, 788, TOPP), a(587, 788), a(587, 238), a(1033, 238), a(1033, 339), a(1103, 339), a(1103, 339, 0)], 'IV-RF-1-CHWS-08');
blue([a(526, 1550), a(581, 1550), a(581, 1500)], [['TES-WC-01', a(581, 1520)]]);
red([a(1103, 316, 0), a(1103, 316), a(1060, 316), a(1060, 213), a(557, 213), a(557, 991), a(387, 991), a(387, 1087)],
  [['-IV-RF-1-CHWR-09', a(988, 213)], ['-IV-RF-1-CHWR-01', a(845, 213)], ['-IV-RF-1-CHWR-09', a(557, 890)], ['-IV-RF-1-CHWR-11', a(557, 985)], ['-IV-RF-1-CHWR-11 TES-WC-01', a(465, 991)], ['-IV-RF-1-CHWR-13', a(387, 1015)], ['CHWP-WC-01B']]);
red([b(567, 785), b(567, 785, OVER), b(415, 785, OVER), b(415, 880, OVER), a(557, 890, OVER), a(557, 890)], '-IV-RF-1-CHWR-10');
calm('red', [a(581, 1113, WAY3 - .24), a(581, 1113), a(557, 1113), a(557, 985)], undefined, 'TES-WC-01'); calm('blue', [a(489, 855, HIGH + .02), a(489, 855, HIGH + .37), a(465, 879, HIGH + .37), a(465, 930, HIGH + .37)], .19, 'MV-RF-1-CHWB-01'); calm('red', [a(465, 930, HIGH + .37), a(465, 991, HIGH + .37), a(465, 991)], .19, 'MV-RF-1-CHWB-01');
calm('red', [a(988, 213), a(988, 167), a(845, 167), a(845, 213)], undefined, '-IV-RF-1-CHWR-02');
// Valve loop at each tank, one size bigger. Each tank line leaves its side between the two motorised valves, rises leaning inward at 45 degrees and passes over the loop.
const FAT = .162, LIFT = .37, fat = (p, way) => { const c = route(p, .3); pipe('blue', c, FAT); arrows('flowS', c, FAT + .0035, { us: 3, vs: .82 }, way); for (let i = 1; i < c.length - 1; i++) bead('blue', c[i], add(unit(add(c[i + 1], c[i], -1)), unit(add(c[i], c[i - 1], -1))), FAT); };
// While the tank is charged, two valves across from each other are open (MV 03 and 05 on X-036): in on one tank line, out on the other. zo: where the line to the 3-way valve leaves.
const loop = (f, x0, x1, z0, z1, zm, zo, e0, e1, nx, t, way) => {
  const m = (x0 + x1) / 2, L = f(x0, zm), R = f(x1, zm), l = [L[0] + LIFT, HIGH + LIFT, L[2]], r = [R[0] - LIFT, HIGH + LIFT, R[2]], n = f(nx, 0)[0], za = f(0, e0)[2], zb = f(0, e1)[2];
  fat([f(m, z0), f(x0, z0), f(x0, z1), f(m, z1)], [[way, L], ['']]); fat([f(m, z0), f(x1, z0), f(x1, z1), f(m, z1)], [['', R], [way, f(x1, zo)], ['']]);
  blue([L, l, [l[0], l[1], za], [n, l[1], za], [n, 2.32, za], [n, 2.32, t.z + 4.2]], way);
  blue([[n, 1.72, t.z + 4.1], [n, 1.72, zb], [n, r[1], zb], [r[0], r[1], zb], r, R], way);
};
loop(a, 453, 526, 1445, 1580, 1505, 1550, 1827, 1862, 357, TANKS[0], 'TES-WC-01'); loop(b, 856, 927, 1403, 1543, 1473, 1497, 1808, 1842, 775, TANKS[1], 'TES-WC-02');

/* side B */
blue([b(892, 978), b(538, 978)], 'MV-RF-2-CHWS-01');
blue([b(538, 1010), b(538, 237), b(143, 237), b(143, 322), b(20, 322), b(20, 322, 0)], [['', b(538, 978)], ['IV-RF-2-CHWS-06', b(538, 805)], ['IV-RF-2-CHWS-08']]);
blue([b(927, 1497), b(954, 1497), b(954, 1231), b(954, 1196, WAY3), b(538, 1196, WAY3), b(538, 1161), b(538, 1010)], [['TES-WC-02', b(596, 1196, WAY3)], ['']]);
red([b(20, 298, 0), b(20, 298), b(123, 298), b(123, 212), b(567, 212), b(567, 932), b(567, 957, JUMP), b(567, 985, JUMP), b(699, 985, JUMP), b(699, 1010), b(699, 1152)],
  [['-IV-RF-2-CHWR-09', b(168, 212)], ['-IV-RF-2-CHWR-01', b(291, 212)], ['-IV-RF-2-CHWR-09', b(567, 785)], ['-IV-RF-2-CHWR-10', b(596, 985, JUMP)], ['-IV-RF-2-CHWR-10 TES-WC-02', b(630, 985, JUMP)], ['-IV-RF-2-CHWR-13', b(699, 1083)], ['CHWP-WC-02B']]);
calm('red', [b(596, 1196, WAY3 - .24), b(596, 1196), b(596, 1025), b(596, 1000, JUMP), b(596, 985, JUMP)], undefined, 'TES-WC-02'); calm('blue', [b(892, 943), b(780, 943)], undefined, 'MV-RF-2-CHWB-01'); calm('red', [b(780, 943), b(630, 943), b(630, 943, JUMP), b(630, 985, JUMP)], .19, 'MV-RF-2-CHWB-01'); calm('red', [b(168, 212), b(168, 161), b(291, 161), b(291, 212)], undefined, '-IV-RF-2-CHWR-02');
for (const p of [a(1103, 327, 0), b(20, 310, 0)]) box('conc', p[0] - .3, p[0] + .3, 0, .25, p[2] - .5, p[2] + .5, .02);

/* pipe supports: a frame across the lines, standing on the platform or on the roof */
const rack = (p, q, y = HIGH) => { const t = y - PR - .02, dx = Math.abs(q[0] - p[0]) > Math.abs(q[2] - p[2]); for (const c of [p, q]) { const g = onDeck(c[0], c[2]) ? DECK : c[2] > 17.3 && c[2] < 27.5 && Math.abs(c[0]) < 16.5 ? BLOCK : 0; box('steel', c[0] - .035, c[0] + .035, g, t, c[2] - .035, c[2] + .035, 0); box('steel', c[0] - .08, c[0] + .08, g, g + .012, c[2] - .08, c[2] + .08, 0); } const x0 = Math.min(p[0], q[0]), x1 = Math.max(p[0], q[0]), z0 = Math.min(p[2], q[2]), z1 = Math.max(p[2], q[2]); box('steel', x0 - (dx ? .08 : .035), x1 + (dx ? .08 : .035), t - .08, t, z0 - (dx ? .035 : .08), z1 + (dx ? .035 : .08), 0); };
for (const z of [327, 447, 590]) rack(a(500, z), a(604, z)); for (const z of [730, 802, 940, 1026, 1204]) rack(a(474, z), a(604, z)); for (const z of [1619, 1740]) rack(a(440, z), a(535, z), HIGH + LIFT); for (const x of [598, 709, 1019]) rack(a(x, 197), a(x, 254)); rack(a(300, 943), a(300, 978)); rack(a(438, 943), a(438, 1008)); rack(a(440, 1350), a(535, 1350));
for (const z of [327, 447, 589, 700, 895]) rack(b(526, z), b(582, z)); for (const z of [589, 800, 872, 1206]) rack(b(878, z), b(941, z)); for (const z of [1620, 1726]) rack(b(856, z), b(927, z), HIGH + LIFT); for (const x of [115, 410, 495]) rack(b(x, 197), b(x, 252)); rack(b(705, 962), b(705, 1000)); rack(b(852, 962), b(852, 995)); rack(b(938, 1300), b(972, 1300)); rack(b(700, 1184), b(700, 1210), WAY3);
for (let x = -13; x <= 13.2; x += 2.6) rack([x, 0, 26.12], [x, 0, 26.95], OVER);

for (const p of [a(387, 1087), a(273, 1087), b(699, 1152), b(810, 1152)]) turn('red', [p[0], p[1] - PR, p[2]], [0, 1, 0], [...Array(9)].map((_, i) => { const t = i / 8 * Math.PI; return [PR - PR * Math.cos(t), (PR + .002) * Math.sin(t)]; }), 20, true);   // closed header corners

/* air separators: in line with the pipe and carried by it */
for (const p of [a(938, 213), b(233, 212)]) {
turn('vgrey', [p[0], HIGH - .45, p[2]], [0, 1, 0], [[0, 0], [.015, .09], [.06, .155], [.12, .177], [1.0, .177], [1.06, .155], [1.105, .09], [1.12, .03], [1.12, .03], [1.15, .03], [1.15, 0]], 32, true); cyl('brass', [p[0], HIGH + .70, p[2]], [p[0], HIGH + .775, p[2]], .03, 14); cyl('zinc', [p[0], HIGH - .02, p[2]], [p[0], HIGH + .02, p[2]], .181, 32);
  for (const q of [-1, 1]) inFrame([p[0] + q * .3175, HIGH, p[2]], [q, 0, 0], [0, 1, 0], () => { flange(-.03); flange(.004); bolts(-.055, .055); });
  cyl('zinc', [p[0], HIGH - .45, p[2]], [p[0], HIGH - .52, p[2]], .02, 8); cyl('brass', [p[0], HIGH - .52, p[2]], [p[0], HIGH - .60, p[2]], .026, 10); box('red', p[0], p[0] + .10, HIGH - .565, HIGH - .553, p[2] - .008, p[2] + .008, .002);
}

/* DN50 connection on a DN150 pipe, as built on site: a weldolet welded on top of the pipe, a threaded elbow, and the valve straight after it. p = pipe axis, z = side the line leaves to */
const UP2 = .32, VAL = .215, outlet = (p, z) => inLayer('c~', () => {
  turn('zinc', [p[0], p[1] + PR - .02, p[2]], [0, 1, 0], [[0, .098], [.025, .094], [.065, .072], [.085, .070], [.085, 0]], 20, true);
  cyl('zinc', add(p, [0, UP2 - .125, 0]), add(p, [0, UP2 - .08, 0]), .070, 16); cyl('zinc', add(p, [0, UP2, z * .08]), add(p, [0, UP2, z * .13]), .070, 16);
  pipe('zinc', route([add(p, [0, UP2 - .11, 0]), add(p, [0, UP2, 0]), add(p, [0, UP2, z * .11])], .085, 5), .062, { seg: 16 });
});

/* pressurisation sets: buffer tank, pump set, expansion tank */
const tube = (m, p, r = .042) => { const c = route(p, .1, 3); inLayer('c~', () => pipe(m, c, r, { seg: 10 })); };
LAYER = '';
for (const [f, t, u, e, m] of [[a, 664, 714, 775, 213], [b, 488, 427, 358, 212]]) {
  const T = f(t, 306), U = f(u, 312), E = f(e, 306); box('conc', Math.min(T[0], E[0]) - .5, Math.max(T[0], E[0]) + .5, DECK, DECK + .06, T[2] - .5, T[2] + .5, .01);
  turn('vgrey', [T[0], DECK + .16, T[2]], [0, 1, 0], [[0, .05], [.02, .16], [.09, .235], [.14, .24], [.60, .24], [.66, .235], [.73, .16], [.75, 0]], 28, true); for (let k = 0; k < 3; k++) { const q = k * 2.09 + .5; cyl('vgrey', [T[0] + .17 * Math.cos(q), DECK + .06, T[2] + .17 * Math.sin(q)], [T[0] + .17 * Math.cos(q), DECK + .24, T[2] + .17 * Math.sin(q)], .016, 6); }
  turn('vgrey', [E[0], DECK + .20, E[2]], [0, 1, 0], [[0, .04], [.02, .22], [.08, .33], [.17, .37], [1.86, .37], [1.95, .33], [2.01, .22], [2.03, .06], [2.06, .06], [2.06, 0]], 36, true); for (let k = 0; k < 3; k++) { const q = k * 2.09; cyl('vgrey', [E[0] + .29 * Math.cos(q), DECK + .06, E[2] + .29 * Math.sin(q)], [E[0] + .29 * Math.cos(q), DECK + .34, E[2] + .29 * Math.sin(q)], .024, 8); }
  cyl('zinc', [E[0], DECK + 1.12, E[2]], [E[0], DECK + 1.15, E[2]], .376, 36);
  box('vgrey', U[0] - .34, U[0] + .34, DECK + .06, DECK + .11, U[2] - .38, U[2] + .32, .01); for (const s of [-.17, .17]) { cyl('zinc', [U[0] + s, DECK + .11, U[2] + .04], [U[0] + s, DECK + .17, U[2] + .04], .085, 18); cyl('zinc', [U[0] + s, DECK + .17, U[2] + .04], [U[0] + s, DECK + .52, U[2] + .04], .062, 18); cyl('casting', [U[0] + s, DECK + .52, U[2] + .04], [U[0] + s, DECK + .80, U[2] + .04], .078, 18); cyl('dark', [U[0] + s, DECK + .80, U[2] + .04], [U[0] + s, DECK + .84, U[2] + .04], .07, 18); }
  for (const s of [-.3, .3]) box('vgrey', U[0] + s - .015, U[0] + s + .015, DECK + .11, DECK + 1.0, U[2] - .26, U[2] - .22, .003); box('vgrey', U[0] - .3, U[0] + .3, DECK + .56, DECK + 1.06, U[2] - .38, U[2] - .26, .015); box('dark', U[0] - .13, U[0] + .13, DECK + .76, DECK + .96, U[2] - .384, U[2] - .379, .002); box('screen', U[0] - .10, U[0] + .10, DECK + .79, DECK + .93, U[2] - .386, U[2] - .384, 0);
  tube('red', [[E[0], DECK + .5, E[2] - .3], [E[0], DECK + .5, E[2] - .6], [E[0], HIGH + UP2, E[2] - .6], [E[0], HIGH + UP2, f(0, m)[2] + .1]], .055); outlet(f(e, m), 1); tube('red', [[T[0], DECK + .13, T[2]], [T[0], DECK + .13, T[2] + .34], [U[0], DECK + .13, T[2] + .34], [U[0], DECK + .13, U[2] + .1]], .025); tube('red', [[U[0] + .3, DECK + .3, U[2]], [E[0], DECK + .3, U[2]]]);
  const q = f(f === a ? 689 : 450, 0)[0], zt = E[2] - .6, M0 = f(0, m)[2], w = Math.sign(U[0] - q); outlet([q, HIGH, M0], 1); tube('red', [[q, HIGH + UP2, M0 + .1], [q, HIGH + UP2, zt], [q, DECK + .36, zt], [q, DECK + .36, U[2]], [U[0] - w * .17, DECK + .36, U[2]]], .055);
  tube('dosing', [[U[0], DECK + .42, U[2] - .3], [U[0], DECK + .42, f(0, 254)[2]], [U[0], .03, f(0, 254)[2]]]);
}

/* chemical dosing tanks */
LAYER = 'c~';
for (const [f, t0, t1, z, x0, x1, zz, j0, j1, h0, h1] of [[a, 566, 600, 64, 569, 687, 139, 634, 672, 213, 238], [b, 526, 562, 61, 470, 562, 147, 525, 479, 212, 237]]) {
  { const p = f(t0, z), Q = f(t1, z); for (let k = 0; k < 3; k++) { const q = k * 2.09 + .6; cyl('steel', [p[0] + .10 * Math.cos(q), DECK, p[2] + .10 * Math.sin(q)], [p[0] + .10 * Math.cos(q), DECK + .32, p[2] + .10 * Math.sin(q)], .013, 6); }
    turn('dosing', [p[0], DECK + .26, p[2]], [0, 1, 0], [[0, .03], [.02, .09], [.06, .125], [.50, .125], [.54, .09], [.56, .055], [.59, .055]], 26, true); pipe('zinc', route([[p[0] + .11, DECK + .72, p[2]], [p[0] + .22, DECK + .72, p[2]], [p[0] + .22, DECK + .88, p[2]]], .04, 3), .016, { seg: 8 }); cyl('brass', [p[0] + .22, DECK + .80, p[2]], [p[0] + .22, DECK + .87, p[2]], .024, 10); turn('zinc', [p[0] + .22, DECK + .88, p[2]], [0, 1, 0], [[0, .018], [.03, .03], [.14, .10], [.145, .10], [.03, .02]], 20);     // feeder with its filling funnel
    for (let k = 0; k < 3; k++) { const q = k * 2.09; cyl('steel', [Q[0] + .08 * Math.cos(q), DECK, Q[2] + .08 * Math.sin(q)], [Q[0] + .08 * Math.cos(q), DECK + .16, Q[2] + .08 * Math.sin(q)], .011, 6); } turn('zinc', [Q[0], DECK + .12, Q[2]], [0, 1, 0], [[0, 0], [.02, .06], [.05, .084], [.94, .084], [.94, .105], [.98, .105], [1.02, .07], [1.05, .055], [1.06, .055]], 26, true); }                                                                       // filter housing
  tube('red', [f(t0, z, DECK + .84), f(t0, z), f(f === a ? t0 : x0, z), f(f === a ? t0 : x0, zz), f(j0, zz)], .055); tube('red', [f(t1, z, DECK + 1.17), f(t1, z), f(x1, z), f(x1, zz), f(j0, zz)], .055); for (const [j, h] of [[j0, h0], [j1, h1]]) { tube('red', [f(j, zz), f(j, zz, HIGH + UP2), add(f(j, h, HIGH + UP2), [0, 0, -.1])], .055); outlet(f(j, h), -1); }
}

/* ---------------------------------------------------- valves, sensors and their tags
   Every tagged part of the roof is drawn here in its place and remembered, so a tap can open its page. Seven groups on each side.
   Names and order follow the schematic, places follow the roof plan and the sections. */
const MORE = { TX: 'Transformer', GEN: 'Generator', GMDB: 'Generator board', MDB: 'Main board', USMDB: 'UPS board', UPS: 'UPS', DB: 'Panel', FUT: 'Fuel tank', FU: 'Fuel pump', FPCP: 'Fuel control panel', GAS: 'Gas extinguishing', BD: 'Busbar', GUI: 'Busway' }, GROUPS = [], NAMES = { IV: 'Isolation valve', MV: 'Motorized control valve', MTWV: 'Motorized 3-way valve', CV: 'Check valve', FTV: 'Flo-Trex valve', ST: 'Strainer', SG: 'Suction guide', PG: 'Pressure gauge', PS: 'Pressure sensor', TS: 'Temperature sensor', TH: 'Thermometer', FM: 'Flow meter', FS: 'Flow switch', BTU: 'BTU meter', DPT: 'Differential pressure', CHWP: 'Chilled water pump', CH: 'Chiller', TES: 'Cold water tank', AS: 'Air separator', PU: 'Pressurisation unit', CD: 'Chemical dosing unit', CRAH: 'Cooling unit' };
{
  const UP = [0, 1, 0], X = [1, 0, 0], Z = [0, 0, 1]; let g;
  const group = (id, name, tag, o) => GROUPS.push(g = { id, name, tag, spots: [], ...o }), spot = (tag, p) => g.spots.push({ tag, p });
  const fit = (tag, p, along, up, shape, h = .27, k = 1.12) => { NOW = tag; inFrame(p, along, up, shape, k); NOW = ''; spot(tag, add(p, unit(up), h * k)); };              // a part in the pipe
  const tap = (tag, p, face, shape, h = .12, r = PR) => { const f = unit(face), o = add(p, f, r); shape(o, f); spot(tag, add(o, f, h)); };                // a part on the skin of the pipe
  const lever = () => butterfly();
  for (const s of [1, 2]) {
    const A = s === 1, f = A ? a : b, n2 = n => ('0' + n).slice(-2), S = (t, n) => `${t}-RF-${s}-CHWS-${n2(n)}`, R = (t, n) => `${t}-RF-${s}-CHWR-${n2(n)}`, c = CH[s - 1], zAt = v => f(0, v)[2];

    /* chiller: supply riser, return riser and the two lines above them */
    group(`CH-WC-0${s}`, 'Chiller', `CH-WC-0${s}`, { wide: A ? [80, 44] : [60, 37], tall: A ? [82, 42] : [82, 42], pin: [c.x, 4, c.z - 8], box: [[c.x - 1.2, DECK, c.z - LEN], [c.x + 1.2, 3.9, c.z]], see: [[c.x - 1.17, TOP, c.z], [c.x - 1.17, TOP, c.z - 7.2], [c.x + 1.17, DECK, c.z - 7.2], [c.x + 1.17, DECK, c.z]] });
    const sx = f(A ? 489 : 892, 0)[0], rx = f(A ? 522 : 927, 0)[0], sz = c.z - SX, rz = c.z - RX, top = (t, x, v, shape, h) => tap(t, [x, HIGH, zAt(v)], UP, shape, h);
    spot(`CH-WC-0${s}`, [c.x + HW, TOP - .1, c.z - 5.1]);
    tap(S('PG', 1), [sx, 1.98, sz], [1, 0, .5], dial, .15); top(S('FS', 1), sx, A ? 733 : 822, flowSwitch); top(S('PS', 1), sx, 744, pressure); top(S('TS', 1), sx, 755, sensor); top(S('TH', 1), sx, 766, thermometer, .24);
    fit(S('FM', 1), f(A ? 489 : 892, A ? 786 : 888), Z, UP, flowMeter, .33); fit(S('IV', 1), f(A ? 489 : 892, A ? 833 : 850), Z, UP, lever);
    fit(R('ST', 1), [rx, 2.03, rz], [0, -1, 0], X, strainer, .2); tap(R('PG', 1), [rx, 2.36, rz], [1, 0, .5], dial, .15); fit(R('IV', 18), [rx, 2.66, rz], UP, X, lever);
    top(R('PS', 1), rx, 538, pressure); top(R('TS', 1), rx, 560, sensor); top(R('TH', 1), rx, 602, thermometer, .24);

    /* two pumps: suction guide, gate valve and gauge before the pump, Flo-Trex valve, gauge and isolation valve after it */
    const P = PUMPS.slice(s * 2 - 2, s * 2), px = P[0][0][0], z0 = P[0][0][2], z1 = P[1][0][2];
    group(`CHWP-WC-0${s}`, 'Pumps', `CHWP-WC-0${s}A, 0${s}B`, { wide: A ? [60, 40] : [120, 29], tall: A ? [55, 40] : [112, 30], pin: [px, 2.8, (z0 + z1) / 2], box: [[px - 1.2, DECK, z0 - .4], [px + 1.2, 3.3, z1 + .4]], see: [] });
    fit(R('IV', 13), A ? a(418, 991) : b(699, 1046), A ? X : Z, UP, lever);
    P.forEach(([m, i, o], k) => {
      const out = Math.sign(i[0] - m[0]), pg = A ? [[2, 5], [3, 4]][k] : [[4, 2], [5, 3]][k], u = [out, 0, 0], w = [-out, 0, 0], zt = m[2] + .43;
      spot(`CHWP-WC-0${s}${'AB'[k]}`, [m[0], PY + .95, m[2]]);
      inFrame([i[0], PY, i[2]], w, UP, () => guide((PY - DECK) / .62), .62); spot(R('SG', 1 + k), [i[0], PY, i[2] + .10]); tap(R('PG', pg[0]), [i[0], 1.86, i[2]], [out, 0, .5], dial, .15); fit(R('IV', 14 + k), [i[0], 2.35, i[2]], UP, u, gate, .475, 1.1);
      inFrame([o[0], PY, o[2]], u, UP, flotrex, .62); spot(R('FTV', 1 + k), [o[0] - out * .04, PY + .02, o[2] + .10]); tap(R('PG', pg[1]), [o[0], 1.90, o[2]], [-out, 0, .5], dial, .15); fit(R('IV', 16 + k), [o[0], 2.56, o[2]], UP, w, lever);
      const y = 1.98, tb = p => pipe('zinc', p, .008, { seg: 6 }); for (const [q, h] of [[i, 2.10], [o, 2.16]]) { const e = Math.sign(q[0] - m[0]); tb([[q[0], h, q[2] + PR], [q[0], h, zt], [m[0] + e * .035, h, zt], [m[0] + e * .035, y, zt]]); }
      box('dark', m[0] - .06, m[0] + .06, y - .05, y + .02, zt - .03, zt + .03, .006); cyl('white', [m[0], y - .06, zt - .04], [m[0], y - .06, zt + .07], .062, 20); cyl('dark', [m[0], y - .06, zt + .07], [m[0], y - .06, zt + .072], .046, 20); cyl('zinc', [m[0], DECK, zt], [m[0], y - .1, zt], .014, 8); spot(R('DPT', 1 + k), [m[0], y - .06, zt + .08]);
    });

    /* tank: charging line, the four-valve loop, the two tank nozzles, the return line with the 3-way and check valves */
    const t = TANKS[s - 1], n = f(A ? 357 : 775, 0)[0], L = (A ? [[453, 1476], [453, 1534], [526, 1534], [526, 1476]] : [[856, 1444], [856, 1507], [927, 1507], [927, 1444]]).map(q => f(...q)), ch = v => f(A ? 489 : 892, v), bk = v => f(A ? 581 : 954, v);
    group(`TES-WC-0${s}`, 'Cold water tank', `TES-WC-0${s}`, { wide: A ? [60, 42] : [54, 38], tall: [82, 44], pin: [t.x, 3.1, t.z], box: [[t.x - 1.05, 1, t.z - 4.2], [t.x + 1.05, 3.1, t.z + 4.2]], see: [[t.x - 1, 2, t.z - 4], [t.x - 1, 2, t.z + 4]] });
    spot(`TES-WC-0${s}`, [t.x + .4, 3.0, t.z + .6]);
    fit(S('IV', 2), ch(A ? 1130 : 1040), Z, UP, lever); fit(S('MV', 2), ch(A ? 1223 : 1256), Z, UP, motorised, .38);
    tap(S('PS', 2), ch(A ? 1281 : 1291), UP, pressure); tap(S('TS', 4), ch(A ? 1323 : 1311), UP, sensor); fit(S('FM', 2), ch(A ? 1374 : 1360), Z, UP, flowMeter, .33);
    L.forEach((p, k) => fit(S('MV', 3 + k), p, Z, UP, motorised, .38, 1.3));
    fit(S('IV', 3), [n, 2.95, zAt(A ? 1827 : 1808)], UP, X, lever); fit(S('IV', 4), [n, 2.55, zAt(A ? 1862 : 1842)], UP, X, lever);
    tap(S('PS', 3), bk(A ? 1281 : 1291), UP, pressure); tap(S('TS', 3), bk(A ? 1323 : 1311), UP, sensor); inFrame(bk(A ? 1221 : 1256), Z, UP, lever, 1.12);     // this last valve is on the roof plan but has no tag
    fit(S('MTWV', 1), A ? a(581, 1113, WAY3) : b(596, 1196, WAY3), A ? Z : X, UP, threeWay, .5); fit(R('IV', 12), A ? a(557, 1085) : b(596, 1089), Z, UP, lever);
    fit(S('CV', 1), A ? a(581, 1008) : b(538, 1043), Z, UP, check, .22); fit(S('IV', 5), A ? a(581, 970) : b(538, 1002), Z, UP, lever);

    /* air separator with its two valves and the bypass valve */
    const as = A ? a(938, 213) : b(233, 212);
    group(`AS-WC-0${s}`, 'Air separator', `AS-WC-0${s}`, { wide: [66, 42], tall: [20, 42], minor: 1, pin: [as[0], HIGH + .6, as[2]], box: [[as[0] - .3, HIGH - .5, as[2] - .3], [as[0] + .3, HIGH + .6, as[2] + .3]], see: [add(as, [0, -.5, 0])] });
    spot(`AS-WC-0${s}`, add(as, [0, .42, 0])); fit(R('IV', 1), A ? a(970, 213) : b(195, 212), X, UP, lever); fit(R('IV', 2), A ? a(924, 167) : b(237, 161), X, UP, lever); fit(R('IV', 3), A ? a(895, 213) : b(272, 212), X, UP, lever);

    /* pressurisation unit: two lines to the return pipe and the make-up water */
    const U = f(A ? 714 : 427, 312), E = f(A ? 775 : 358, 306), q = f(A ? 689 : 450, 0)[0], small = fn => () => fn(.042);
    group(`PU-WC-0${s}`, 'Pressurisation unit', `PU-WC-0${s}`, { wide: A ? [-58, 30] : [-122, 30], tall: A ? [-58, 34] : [-122, 34], minor: 1, pin: [U[0], DECK + 1.2, U[2]], box: [[Math.min(E[0], U[0]) - 1.1, DECK, U[2] - .5], [Math.max(E[0], U[0]) + 1.1, 3.0, U[2] + .4]], see: [[E[0], 2.9, E[2]], [E[0], DECK, E[2]], f(A ? 664 : 488, 306, DECK)] });
    spot(`PU-WC-0${s}`, [U[0], DECK + 1.06, U[2] - .32]); for (const [k, x] of [[4, E[0]], [5, q]]) fit(R('IV', k), [x, HIGH + UP2, zAt(A ? 213 : 212) + VAL], Z, UP, () => ball(.055), .15, 1);
    fit(`IV-RF-${s}-CWS-PU-0${s}`, [U[0], DECK + .42, zAt(281)], Z, UP, small(ball), .11, 1); fit(`FM-RF-${s}-CWS-PU-01`, [U[0], DECK + .42, zAt(267)], Z, UP, small(smallMeter), .17, 1);

    /* chemical dosing: two pots between the supply and the return pipe */
    const pots = [f(A ? 566 : 526, A ? 64 : 61), f(A ? 600 : 562, A ? 64 : 61)], big = () => ball(.055);
    group(`CD-WC-0${s}`, 'Chemical dosing unit', `CD-WC-0${s}`, { wide: [64, 38], tall: A ? [45, 42] : [-22, 42], minor: 1, pin: [(pots[0][0] + pots[1][0]) / 2, 2, pots[0][2]], box: [[pots[0][0] - .3, DECK, pots[0][2] - .3], [pots[1][0] + .3, 1.8, pots[0][2] + .3]], see: [[pots[0][0], DECK, pots[0][2]]] });
    spot(`CD-WC-0${s}`, [pots[0][0], DECK + .62, pots[0][2] + (.13)]); const by = p => add(p, [0, 0, -VAL]); fit(S('IV', 9), by(A ? a(672, 238, HIGH + UP2) : b(479, 237, HIGH + UP2)), Z, UP, big, .15, 1); fit(R('IV', 6), by(A ? a(634, 213, HIGH + UP2) : b(525, 212, HIGH + UP2)), Z, UP, big, .15, 1);
    fit(R('IV', 7), A ? a(566, 105) : b(562, 109), Z, UP, big, .15, 1); fit(R('IV', 8), A ? a(687, 103) : b(470, 112), Z, UP, big, .15, 1);

    /* main pipes: to the floors, to the other side, the bypass and the energy meter */
    const mid = A ? a(620, 911, OVER + .3) : b(538, 900, HIGH + .3);
    group(`PIPES-${'AB'[s - 1]}`, 'Main pipes', `side ${'AB'[s - 1]}`, { wide: A ? [60, 42] : [75, 46], tall: A ? [90, 42] : [15, 42], minor: 1, pin: mid, box: null, see: [] });
    const ov = v => A ? a(v, 911, OVER) : b(538, v), rd = v => f(A ? 557 : 567, v);
    fit(S('MV', 1), A ? a(533, 911, 3.72) : b(803, 978), X, UP, motorised, .38); fit(`MV-RF-${s}-CHWB-01`, A ? a(465, 930, HIGH + .37) : b(780, 943), A ? Z : X, UP, motorised, .38);
    tap(S('TS', 2), A ? a(489, 880) : b(892, 961), UP, sensor); tap(S('TS', 5), ov(A ? 602 : 957), UP, sensor); tap(S('TS', 6), ov(A ? 614 : 940), UP, sensor);
    fit(S('IV', 6), ov(A ? 632 : 852), A ? X : Z, UP, lever); fit(S('IV', 7), A ? a(718, 911, OVER) : b(483, 805, OVER), X, UP, lever); fit(S('IV', 8), A ? a(659, 836, TOPP) : b(538, 750), Z, UP, lever);
    fit(R('IV', 9), rd(A ? 768 : 751), Z, UP, lever); fit(R('IV', 10), A ? a(732, 890, OVER) : b(567, 852), A ? X : Z, UP, lever); fit(R('IV', 11), A ? a(557, 906) : b(472, 785, OVER), A ? Z : X, UP, lever);
    fit(R('FM', 1), rd(A ? 926 : 878), Z, [1, .35, 0], flowMeter, .33); tap(R('TS', 3), rd(A ? 951 : 903), UP, sensor); tap(R('TS', 2), rd(A ? 968 : 915), UP, sensor);
    if (A) { box('white', -16.28, -16.02, 2.0, 2.36, 27.55, 27.65, .01); box('screen', -16.24, -16.06, 2.2, 2.3, 27.65, 27.652, 0); spot(R('BTU', 1), [-16.15, 2.18, 27.67]); }       // meter box: on the wall at side A, on a pipe support at side B
    else { const e = b(582, 895); box('white', e[0] + .035, e[0] + .135, 2.0, 2.36, e[2] - .13, e[2] + .13, .01); box('screen', e[0] + .135, e[0] + .137, 2.2, 2.3, e[2] - .09, e[2] + .09, 0); spot(R('BTU', 1), [e[0] + .15, 2.18, e[2]]); }
  }
}

for (const g of GROUPS) if (/^(TES|AS|CD|PIPES)/.test(g.id)) g.mode = 'c';
LAYER = '';

/* VRF outdoor units on the roof slab */
const VRF_FANS = [];
for (const p of [a(737, 71), a(834, 71), a(931, 71), b(202, 71), b(299, 71), b(396, 71)]) {
  const [x, , z] = p; for (const s of [-.45, .45]) box('conc', x + s - .1, x + s + .1, 0, .12, z - .42, z + .42, .01); box('vrf', x - .62, x + .62, .12, 1.72, z - .383, z + .383, .015);
  for (const s of [-1, 1]) for (let k = 0; k < 14; k++) box('dark', x - .56, x + .56, .72 + k * .062, .745 + k * .062, z + s * .383 - .004, z + s * .383 + .004, 0);
  for (const s of [-.3, .3]) VRF_FANS.push([x + s, 1.70, z, .5]);
}
const roofBins = bins;

/* =============================================================== the first floor
   Drawn when it is first opened. Metres in the same frame as the roof; y up from the floor slab, raised floor at FL.
   All pipes run under the raised floor: the DN150 ring low (MY), the branches above it (BY). Places are read from the two halves of the plan:
   every reader below turns plan numbers into metres. Each unit: the tee and the corners of its two branches, then its parts [number, side they face]. */
const FL = .585, MY = .30, BY = .487, MR = .109, FLOOR = [[-25.2, 9.55, -7.5, 44.45], [7.5, 9.55, 25.2, 44.45], [-7.5, 25.6, 7.5, 31.2]];
const COLUMNS = [[[265, 182, 286, 207], [265, 452, 286, 492], [265, 799, 286, 839], [265, 1146, 286, 1186], [265, 1431, 286, 1457], [562, 182, 583, 207], [560, 452, 594, 476], [560, 807.5, 596, 829], [560, 1160, 594, 1184], [562, 1431, 583, 1455]],
  [[1040, 172, 1061, 197], [1040, 442, 1061, 482], [1040, 789, 1061, 829], [1040, 1136, 1061, 1176], [1040, 1421, 1061, 1447], [743, 172, 764, 197], [733, 442, 767, 466], [728, 798, 767, 822.6], [733, 1154, 767, 1177], [743, 1421, 764, 1445]]];   // concrete columns: the pipes bend round the three in the corridor
function firstFloor() {
  FLOORED = 1; LAYER = 'c~'; const keep = bins; bins = {}; const units = [], caps = [], UP = [0, 1, 0], N = [0, 0, -1], S = [0, 0, 1], E = [1, 0, 0], W = [-1, 0, 0], neg = v => mul(v, -1);
  const read = (x0, z0, k, e, g) => (x, z, y = BY) => [(x0 + x / k - e) * .025904, y, (z0 + z / k - g) * .025904 + 27];
  const a1 = read(500, 250, 4.7115, 1200, 819), a2 = read(510, 480, 6.282, 1200, 819), a3 = read(510, 820, 5.833, 1200, 819), a4 = read(230, 1160, 4.263, 1200, 819), am = read(0, 0, 1, 1200, 819);
  const b1 = read(420, 240, 4.7115, 126, 809), b2 = read(670, 450, 5.833, 126, 809), b3 = read(670, 790, 5.160, 126, 809), b4 = read(590, 1180, 4.263, 126, 809), bm = read(0, 0, 1, 126, 809);
  const cap = (a, b, r, own, net) => caps.push({ a, b, r, own, net }), lay = (p, r, own, net) => { for (let i = 0; i < p.length - 1; i++) cap(p[i], p[i + 1], r, own, net); };
  const go = (net, c, r, way) => { const big = r > .08; arrows('flow' + net, c, r + .0025, { seg: big ? 20 : 14, us: big ? 3 : 2, vs: big ? .72 : .42 }, way); };
  const line = (net, p, r, R, own, way) => { const c = route(p, R, 4), m = net === 'S' ? 'blue' : 'red', big = r > .08; pipe(m, c, r, { seg: big ? 20 : 14 }); if (way !== undefined) go(net, c, r, way); lay(c, r, own, net);
    if (big) for (let i = 1; i < c.length - 1; i++) bead(m, c[i], add(unit(add(c[i + 1], c[i], -1)), unit(add(c[i], c[i - 1], -1))), r); };
  const align = (p, q, ax) => { const o = [...q]; o[ax] = p[ax]; return o; };

  /* the ring, from the pipes that come down on side A round to the ones that go up on side B */
  const xs = a3(653, 0)[0], xr = a3(528, 0)[0], bs = b3(188, 0)[0], br = b3(308, 0)[0], y = MY, TOPP1 = 2.9, As = a1(1834, 796, y), Ar = a1(1834, 748, y), Bs = b1(90, 756, y), Br = b1(90, 673, y), zs = a4(0, 380)[2], zr = a4(0, 452)[2], ys = b4(0, 270)[2], yr = b4(0, 336)[2], ms = am(0, 843)[2], mr = am(0, 867)[2];
  const ring = {
    S: [[As[0], TOPP1, As[2]], As, [xs, y, As[2]], [xs, y, zs], [a4(2046, 0)[0], y, zs], [a4(2046, 0)[0], y, ms], [bm(332, 0)[0], y, ms], [bm(332, 0)[0], y, bm(0, 913)[2]], [b4(168, 0)[0], y, bm(0, 913)[2]], [b4(168, 0)[0], y, ys], [bs, y, ys], [bs, y, Bs[2]], Bs, [Bs[0], TOPP1, Bs[2]]],
    R: [[Ar[0], TOPP1, Ar[2]], Ar, [xr, y, Ar[2]], [xr, y, a3(0, 40)[2] - .37], [a3(598, 0)[0], y, a3(0, 40)[2] - .37], [a3(598, 0)[0], y, a3(0, 108)[2]], [xr, y, a3(0, 108)[2]], [xr, y, zr], [a4(2097, 0)[0], y, zr], [a4(2097, 0)[0], y, mr], [bm(320, 0)[0], y, mr], [bm(320, 0)[0], y, bm(0, 933)[2]], [b4(107, 0)[0], y, bm(0, 933)[2]], [b4(107, 0)[0], y, yr], [b3(299, 0)[0], y, yr],
      [b3(299, 0)[0], y, b3(0, 2025)[2]], [b3(276, 0)[0], y, b3(0, 1985)[2]], [b3(276, 0)[0], y, b3(0, 1890)[2]], [br, y, b3(0, 1845)[2]], [br, y, b3(0, 255)[2]], [b3(236, 0)[0], y, b3(0, 255)[2]], [b3(236, 0)[0], y, b2(0, 1985)[2]], [br, y, b2(0, 1985)[2]], [br, y, b2(0, 205)[2]], [b2(283, 0)[0], y, b2(0, 135)[2]], [b2(283, 0)[0], y, b1(0, 940)[2]], [b1(1453, 0)[0], y, b1(0, 890)[2]], [b1(1453, 0)[0], y, Br[2]], Br, [Br[0], TOPP1, Br[2]]] };
  const HALF = [], TEES = { S: [], R: [] };                    // the ring in its two halves, side A first, each drawn the way its water runs when everything is in service
  for (const [net, R] of [['S', .2], ['R', .15]]) {
    const L = ring[net], i = L.findIndex((p, k) => k && L[k - 1][0] < 0 && p[0] > 0), mid = [0, MY, L[i][2]]; [[...L.slice(0, i), mid], [...L.slice(i).reverse(), mid]].forEach((h, s) => { if (net === 'R') h.reverse(); line(net, h, MR, R, 'ring'); HALF.push([net, h, R, s === (net === 'S' ? 0 : 1) ? 1 : -1]); });
  }
  const ringArrows = () => { for (const [net, h, R, way] of HALF) {      // way 1: drawn from side A to side B. Between two units the water is that of the valve on that side of the unit before.
    const c = route(h, R, 4), at = T => { let s = 0, m = 9, u; for (let i = 0; i < c.length - 1; i++) { const d = add(c[i + 1], c[i], -1), l = Math.hypot(...d), t = Math.max(0, Math.min(l, dot(add(T, c[i], -1), unit(d)))), g = Math.hypot(...add(T, add(c[i], unit(d), t), -1)); if (g < m) { m = g; u = s + t; } s += l; } return m < .01 ? u : null; };
    const on = TEES[net].map(t => ({ ...t, u: at(t.T) })).filter(t => t.u !== null).sort((p, q) => p.u - q.u), v = (t, i) => (way > 0 ? '' : '-') + t.v[i];
    go(net, c, MR, [[v(on[0], way > 0 ? 0 : 1), on[0].T], ...on.map((t, i) => [v(t, way > 0 ? 1 : 0), i + 1 < on.length ? on[i + 1].T : undefined])]);
  } };
  const onRing = (net, p) => { let b, m = 9; const L = ring[net]; for (let i = 1; i < L.length - 2; i++) { const u = add(L[i + 1], L[i], -1), l = Math.hypot(...u), t = Math.max(0, Math.min(l, dot(add(p, L[i], -1), unit(u)))), q = add(L[i], unit(u), t), d = Math.hypot(q[0] - p[0], q[2] - p[2]); if (d < m) { m = d; b = { q, u: unit(u) }; } } return b; };

  let g; const spot = (tag, p) => g.spots.push({ tag, p });
  const disc = (p, n, r, h, own) => { const [A, B] = basis(unit(n)); for (let i = 0; i < 8; i++) { const t = i * Math.PI / 4; cap(p, add(add(p, A, (r - h) * Math.cos(t)), B, (r - h) * Math.sin(t)), h, own); } };
  const valve = (tag, p, along, face, k) => { NOW = tag; inFrame(p, along, face, butterfly, k); NOW = ''; spot(tag, add(p, unit(face), .27 * k)); disc(p, along, .148 * k, .078 * k, tag); const h = add(p, unit(face), .27 * k); cap(p, h, .03 * k, tag); cap(h, add(h, unit(along), .33 * k), .025 * k, tag); };
  const wheel = (tag, p, along, face, r) => { inFrame(p, along, face, () => ball(r)); spot(tag, add(p, unit(face), r + .12)); cap(p, p, r * 1.5, tag); cap(p, add(p, unit(face), r + .13), .03, tag); disc(add(p, unit(face), r + .118), face, .057, .008, tag); };
  const hose = (p, d, r) => { const l = .17; turn('rubber', add(p, d, -l / 2), d, [[0, r * .9], [.03, r * .9], [.045, r * 1.04], [.125, r * 1.04], [.14, r * .9], [l, r * .9]], 18, true); for (const q of [-1, 1]) cyl('zinc', add(p, d, q * .07 - .012), add(p, d, q * .07 + .012), r * 1.06, 18); };
  const near = (P, p) => { let b, m = 9; for (let i = 0; i < P.length - 1; i++) { const u = add(P[i + 1], P[i], -1), l = Math.hypot(...u); if (l < .01 || Math.abs(u[1]) > .5 * l) continue; const t = Math.max(0, Math.min(l, dot(add(p, P[i], -1), unit(u)))), q = add(P[i], unit(u), t), d = Math.hypot(q[0] - p[0], q[2] - p[2]); if (d < m) { m = d; b = { q, u: unit(u) }; } } return b; };

  /* one unit: k = place on the ring (gives the valve numbers), j = gauge number, z = pipe size, o = plan numbers */
  const unitAt = (name, s, k, j, r, kind, f, o) => {
    const n2 = n => ('0' + n).slice(-2), t = (x, i) => `IV-1F-${s}-${x}-${n2(3 * k + i)}`, lay0 = p => p.map(([x, z]) => f(x, z)), own = name;
    g = { id: 'CRAH-WC-' + name, name: 'Cooling unit', tag: 'CRAH-WC-' + name, short: name, floor: 1, spots: [] }; units.push(g);
    const [bx0, bz0, bx1, bz1] = o.box, A = f(bx0, bz0), B = f(bx1, bz1); crah(A[0], B[0], A[2], B[2], o.front, kind);
    g.box = [[A[0], FL, A[2]], [B[0], FL + 1.97, B[2]]]; g.pin = [(A[0] + B[0]) / 2, FL + 1.97, (A[2] + B[2]) / 2]; const c = [(A[0] + B[0]) / 2, FL + 1.99, (A[2] + B[2]) / 2]; spot('CRAH-WC-' + name, c);
    const path = {}; for (const net of ['S', 'R']) {
      const P = lay0(o[net]), tee = onRing(net, P[0]), T = [tee.q[0], MY, tee.q[2]]; for (let i = 1; i < P.length; i++) { const ax = Math.abs(P[i][0] - P[i - 1][0]) > Math.abs(P[i][2] - P[i - 1][2]) ? 2 : 0; if (i === 1) P[0] = [T[0], BY, T[2]]; P[i] = align(P[i - 1], P[i], ax); }
      path[net] = P; const L = [T, ...P, [P[P.length - 1][0], FL + .02, P[P.length - 1][2]]]; const me = 'CRAH-WC-' + name, both = `${me} IV-1F-${s}-CHWB-${n2(k + 1)}`, cut = near(P, f(...o.by[net === 'S' ? 0 : o.by.length - 1])).q; line(net, net === 'S' ? L : [...L].reverse(), r, .07, own, net === 'S' ? [[both, cut], [me]] : [[me, cut], [both]]); TEES[net].push({ T, v: [t('CHW' + net, 1), t('CHW' + net, 3)] });
      cyl(net === 'S' ? 'blue' : 'red', [T[0], MY + MR - .012, T[2]], [T[0], MY + MR + .03, T[2]], r * 1.55, 18, r * 1.05);   // weldolet on the ring
      for (const [i, x, z, face] of o['v' + net]) { const q = onRing(net, x.at || f(x, z)), d = add(T, q.q, -1); valve(t('CHW' + net, i), [q.q[0], MY, q.q[2]], mul(q.u, Math.sign(dot(d, q.u)) || 1), face, .84); }
      const [ix, iz, iface] = o['i' + net], q = near(P, f(ix, iz)), along = mul(q.u, -1); (r > .05 ? (a, b, c, d) => valve(a, b, c, d, .5) : (a, b, c, d) => wheel(a, b, c, d, r))(t('CHW' + net, 2), q.q, along, iface);
      const [px, pz, pf] = o['p' + net], w = near(P, f(px, pz)).q, face = unit(add(pf, UP, .30)), skin = add(w, face, r); inFrame([0, 0, 0], E, UP, () => dial(skin, face)); spot(`PG-1F-${s}-CHW${net}-${n2(j)}`, add(skin, face, .15)); cap(skin, add(skin, face, .15), .045, 'PG' + net + name);
      const [tx, tz, tf] = o['t' + net], w2 = near(P, f(tx, tz)).q, sk = add(w2, tf, r); sensor(sk, tf); cap(sk, add(sk, tf, .15), .024, 'TS' + net + name);
      const [hx, hz] = o['h' + net], h = near(P, f(hx, hz)); hose(h.q, h.u, r);
    }
    const [sx, sz] = o.st, q = near(path.S, f(sx, sz)); inFrame(q.q, q.u, UP, () => inFrameIn([0, 0, 0], [1, 0, 0], strainerDown), r / .115); spot(`ST-1F-${s}-CHWS-${n2(k + 1)}`, add(q.q, UP, r + .01)); cap(q.q, q.q, .15 * r / .115, 'ST' + name); cap(q.q, add(add(q.q, q.u, .145 * r / .115), UP, -.21 * r / .115), .1 * r / .115, 'ST' + name);
    const Y = lay0(o.by); { const s0 = near(path.S, Y[0]).q, s1 = near(path.R, Y[Y.length - 1]).q; Y[0] = s0; for (let i = 1; i < Y.length; i++) Y[i] = align(Y[i - 1], i === Y.length - 1 ? s1 : Y[i], Math.abs(o.by[i][0] - o.by[i - 1][0]) > Math.abs(o.by[i][1] - o.by[i - 1][1]) ? 2 : 0);
      const V = near(Y, f(...o.bv)), iV = Y.findIndex((p, i) => i < Y.length - 1 && dot(add(V.q, p, -1), V.u) >= -.001 && dot(add(Y[i + 1], V.q, -1), V.u) >= -.001 && Math.hypot(...cross(add(V.q, p, -1), V.u)) < .01);
      const tag = `IV-1F-${s}-CHWB-${n2(k + 1)}`; for (const [m, net, c] of [['blue', 'S', route([...Y.slice(0, iV + 1), V.q], .07, 4)], ['red', 'R', [V.q, ...Y.slice(iV + 1)]]]) { pipe(m, c, r, { seg: 14 }); go(net, c, r, tag); } lay(route(Y, .07, 4), r, own, 'B'); if (r > .05) valve(tag, V.q, V.u, o.bv2, .42); else wheel(tag, V.q, V.u, o.bv2, r); }
    g.see = [g.box[0], g.box[1]]; [g.wide, g.tall] = o.eye;
  };
  const D65 = .054, D50 = .047, D40 = .042;

  /* downflow cooling unit: frame under the floor, dark cabinet, doors and display on the front, air inlet with filters on top */
  function crah(x0, x1, z0, z1, front, doors) {
    const cx = (x0 + x1) / 2, cz = (z0 + z1) / 2, wx = x1 - x0, wz = z1 - z0, long = front[0] ? wz : wx, deep = front[0] ? wx : wz;
    inFrame([cx, FL, cz], cross(UP, front), UP, () => inLayer('', () => {        // here: x along the front, y up, z out of the front
      const h = 1.97, w = long / 2, d = deep / 2; box('crah', -w, w, .09, h - .05, -d, d - .02, .012); box('dark', -w + .02, w - .02, 0, .09, -d + .02, d - .05, 0); box('crah', -w, w, h - .05, h, -d, -d + .06, .006); box('crah', -w, w, h - .05, h, d - .08, d - .02, .006); for (const e of [-1, 1]) box('crah', e > 0 ? w - .06 : -w, e > 0 ? w : -w + .06, h - .05, h, -d + .06, d - .08, .006);
      box('filter', -w + .06, w - .06, h - .05, h - .035, -d + .06, d - .08, 0); for (let i = 1, n = Math.round(long / .42); i < n; i++) { const x = -w + .06 + (long - .12) * i / n; box('crah', x - .012, x + .012, h - .036, h - .012, -d + .06, d - .08, .002); }
      const l = long / doors; for (let i = 0; i < doors; i++) { const a = -w + i * l + .006, b = a + l - .012; box('crahDoor', a, b, .10, h - .06, d - .02, d, .006); box('zinc', b - .055, b - .035, .95, 1.10, d, d + .012, .003); for (const y of [.35, 1.7]) box('dark', b - .052, b - .038, y, y + .04, d, d + .006, .002); }
      const m = doors > 2 ? 0 : -l / 2 * (doors > 1 ? 1 : 0); box('dark', m - .13, m + .13, 1.42, 1.62, d, d + .012, .004); box('screen', m - .09, m + .09, 1.45, 1.59, d + .012, d + .014, 0); box('lamp', m + .10, m + .115, 1.51, 1.525, d + .012, d + .016, 0);
    }));
  }
  function strainerDown() { cyl('brass', [-.15, 0, 0], [-.115, 0, 0], .135, 6); cyl('brass', [.115, 0, 0], [.15, 0, 0], .135, 6); cyl('brass', [-.115, 0, 0], [.115, 0, 0], .125, 18); cyl('brass', [-.03, 0, 0], [.10, -.17, 0], .085, 16); cyl('brass', [.10, -.17, 0], [.125, -.20, 0], .10, 6); }

  const eastish = [[14, 50], [14, 58]], westish = [[166, 50], [166, 58]];
  unitAt('LV-A-01', 1, 0, 1, D50, 2, a1, { box: [107, 338, 425, 499.5], front: N, eye: [[-52, 50], [-60, 56]], S: [[1136, 796], [1136, 197], [404, 197], [404, 365]], R: [[1056, 748], [1056, 286], [448, 286], [448, 386], [404, 386]], vS: [[1, 1272, 796, S], [3, 1053, 796, S]], vR: [[1, 1224, 748, N], [3, 1007, 748, N]], iS: [1136, 425, W], iR: [1056, 411, W], by: [[1136, 501], [1056, 501]], bv: [1096, 501], bv2: N, st: [1136, 348], pS: [598, 197, S], tS: [650, 197, S], pR: [613, 286, N], tR: [537, 286, N], hS: [404, 240], hR: [448, 330] });
  unitAt('LV-A-02', 1, 1, 2, D50, 2, a1, { box: [487, 338, 806, 499.5], front: N, eye: [[-30, 52], [-30, 58]], S: [[949, 796], [949, 365], [785, 365]], R: [[868, 748], [868, 411], [785, 411], [785, 386]], vS: [[1, 990, 796, S], [3, 771, 796, S]], vR: [[1, 909, 748, N], [3, 556, 748, N]], iS: [949, 580, E], iR: [868, 580, W], by: [[949, 635], [868, 635]], bv: [909, 635], bv2: N, st: [949, 502], pS: [949, 466, E], tS: [949, 436, E], pR: [868, 455, W], tR: [868, 490, W], hS: [915, 365], hR: [832, 411] });
  unitAt('DH1-01', 1, 2, 3, D65, 3, a2, { box: [168, 82, 384, 699], front: E, eye: eastish, S: [[703, 785], [324, 785], [324, 662]], R: [[568, 890], [295, 890], [295, 662]], vS: [[1, ...inA(a1, 575, 893), E], [3, 703, 976, W]], vR: [[1, ...inA(a1, 474, 815), W], [3, 568, 1137, W]], iS: [489, 785, N], iR: [440, 890, S], by: [[524, 785], [524, 890]], bv: [524, 838], bv2: W, st: [422, 785], pS: [385, 785, S], tS: [353, 785, N], pR: [378, 890, S], tR: [332, 890, S], hS: [324, 735], hR: [295, 735] });
  unitAt('DH1-02', 1, 3, 4, D65, 3, a2, { box: [166, 978, 382, 1595], front: E, eye: eastish, S: [[703, 1663], [322, 1663], [322, 1558]], R: [[568, 1803], [293, 1803], [293, 1558]], vS: [[1, 703, 1262, W], [3, 703, 1829, W]], vR: [[1, 568, 1403, W], [3, 568, 1935, W]], iS: [488, 1663, N], iR: [436, 1803, S], by: [[525, 1663], [525, 1803]], bv: [525, 1730], bv2: W, st: [420, 1663], pS: [384, 1663, S], tS: [352, 1663, S], pR: [374, 1803, S], tR: [330, 1803, S], hS: [322, 1614], hR: [293, 1614] });
  unitAt('DH1-03', 1, 4, 5, D65, 3, a3, { box: [149, 92, 349, 664], front: E, eye: eastish, S: [[653, 545], [293, 545], [293, 631]], R: [[528, 686], [266, 686], [266, 631]], vS: [[1, 653, 162, W], [3, 653, 791, W]], vR: [[1, 528, 258, W], [3, 528, 831, W]], iS: [497, 545, N], iR: [445, 686, S], by: [[590, 545], [590, 592], [487, 592], [487, 686]], bv: [487, 638], bv2: W, st: [440, 545], pS: [404, 545, N], tS: [368, 545, N], pR: [400, 686, S], tR: [366, 686, S], hS: [293, 586], hR: [308, 686] });
  unitAt('DH1-04', 1, 5, 6, D65, 3, a3, { box: [149, 704, 349, 1277], front: E, eye: eastish, S: [[653, 1128], [293, 1128], [293, 1243]], R: [[528, 1320], [266, 1320], [266, 1243]], vS: [[1, 653, 1046, W], [3, 653, 1381, W]], vR: [[1, 528, 1036, W], [3, 528, 1488, W]], iS: [488, 1128, N], iR: [440, 1320, S], by: [[587, 1128], [587, 1221], [479, 1221], [479, 1320]], bv: [479, 1270], bv2: W, st: [434, 1128], pS: [396, 1128, S], tS: [362, 1128, S], pR: [396, 1320, S], tR: [362, 1320, S], hS: [293, 1188], hR: [308, 1320] });
  unitAt('DH1-05', 1, 6, 7, D65, 3, a3, { box: [149, 1337, 349, 1910], front: E, eye: eastish, S: [[653, 1804], [293, 1804], [293, 1875]], R: [[528, 1942], [266, 1942], [266, 1875]], vS: [[1, 653, 1664, W], [3, ...inA(a4, 1671, 186), E]], vR: [[1, 528, 1625, W], [3, ...inA(a4, 1579, 167), W]], iS: [491, 1804, N], iR: [440, 1942, S], by: [[594, 1804], [594, 1851], [487, 1851], [487, 1942]], bv: [487, 1892], bv2: W, st: [434, 1804], pS: [396, 1804, N], tS: [364, 1804, N], pR: [396, 1942, N], tR: [362, 1942, N], hS: [293, 1842], hR: [308, 1942] });
  unitAt('TPR1-02', 1, 8, 9, D40, 1, a4, { box: [82, 788, 228, 984.5], front: E, eye: [[75, 50], [80, 58]], S: [[1773, 380], [1773, 775], [202, 775], [202, 966]], R: [[1743, 452], [1743, 700], [181, 700], [181, 966]], vS: [[1, 1728, 380, N], [3, 1808, 380, S]], vR: [[1, 1680, 452, S], [3, 1810, 452, S]], iS: [400, 775, S], iR: [431, 700, S], by: [[481, 775], [481, 700]], bv: [481, 737], bv2: E, st: [357, 775], pS: [274, 775, S], tS: [314, 775, S], pR: [336, 700, S], tR: [380, 700, S], hS: [202, 820], hR: [282, 700] });
  unitAt('TPR1-01', 1, 7, 8, D40, 1, a4, { box: [1967, 1024, 2113, 1220.5], front: W, eye: [[24, 50], [30, 58]], S: [[1914, 380], [1914, 796], [1994, 796], [1994, 1042]], R: [[1951, 452], [1951, 730], [2060, 730], [2060, 1042], [2014, 1042]], vS: [[1, 1868, 380, N], [3, 1984, 380, N]], vR: [[1, 1868, 452, S], [3, 2011, 452, S]], iS: [1994, 838, W], iR: [2060, 862, E], by: [[1972, 796], [1972, 730]], bv: [1972, 763], bv2: E, st: [1994, 888], pS: [1994, 960, E], tS: [1994, 926, E], pR: [2060, 945, E], tR: [2060, 906, E], hS: [1994, 1005], hR: [2060, 1003] });

  unitAt('TPR2-02', 2, 9, 9, D40, 1, b4, { box: [1938, 668, 2084, 864.5], front: W, eye: [[105, 50], [100, 58]], S: [[496, 177], [645, 177], [645, 687], [1965, 687]], R: [[588, 147], [690, 147], [690, 608], [1985, 608], [1985, 687]], vS: [[1, 403, 270, N], [3, 496, 122, W]], vR: [[1, 588, 259, E], [3, 588, 45, E]], iS: [1731, 687, S], iR: [1734, 608, S], by: [[1676, 687], [1676, 608]], bv: [1676, 648], bv2: W, st: [1778, 687], pS: [1819, 687, S], tS: [1860, 687, S], pR: [1819, 608, S], tR: [1860, 608, S], hS: [1910, 687], hR: [1908, 608] });
  unitAt('TPR2-01', 2, 10, 8, D40, 1, b4, { box: [51, 902, 198, 1100], front: E, eye: [[160, 50], [150, 58]], S: [[304, 270], [304, 657], [262, 657], [262, 1081], [170, 1081]], R: [[249, 336], [249, 620], [150, 620], [150, 1081]], vS: [[1, 259, 270, N], [3, 348, 270, S]], vR: [[1, 166, 336, S], [3, 486, 336, S]], iS: [262, 730, W], iR: [150, 730, W], by: [[262, 688], [150, 688]], bv: [203, 688], bv2: N, st: [262, 780], pS: [262, 862, E], tS: [262, 822, W], pR: [150, 806, E], tR: [150, 772, E], hS: [222, 1081], hR: [150, 860] });
  unitAt('DH2-05', 2, 11, 7, D65, 3, b3, { box: [462, 1358, 640, 1867], front: W, eye: westish, S: [[188, 1306], [496, 1306], [496, 1383]], R: [[308, 1499], [520, 1499], [520, 1383]], vS: [[1, 188, 2043, W], [3, 188, 1245, E]], vR: [[1, 308, 1733, E], [3, 308, 1118, E]], iS: [335, 1306, N], iR: [388, 1499, S], by: [[248, 1306], [248, 1390], [357, 1390], [357, 1499]], bv: [357, 1444], bv2: E, st: [382, 1306], pS: [441, 1306, S], tS: [412, 1306, N], pR: [424, 1499, S], tR: [450, 1499, S], hS: [496, 1343], hR: [520, 1434] });
  unitAt('DH2-04', 2, 12, 6, D65, 3, b3, { box: [462, 782, 640, 1291], front: W, eye: westish, S: [[188, 736], [496, 736], [496, 807]], R: [[308, 902], [520, 902], [520, 807]], vS: [[1, 188, 1130, E], [3, 188, 680, E]], vR: [[1, 308, 1033, E], [3, 308, 552, E]], iS: [351, 736, N], iR: [386, 902, S], by: [[237, 736], [237, 802], [333, 802], [333, 902]], bv: [333, 851], bv2: E, st: [402, 736], pS: [462, 736, N], tS: [436, 736, S], pR: [422, 902, S], tR: [450, 902, S], hS: [496, 772], hR: [520, 852] });
  unitAt('DH2-03', 2, 13, 5, D65, 3, b3, { box: [462, 212, 640, 720], front: W, eye: westish, S: [[188, 187], [496, 187], [496, 236]], R: [[308, 370], [520, 370], [520, 236]], vS: [[1, 188, 432, E], [3, ...inA(b2, 212, 1847), E]], vR: [[1, 308, 463, E], [3, ...inA(b2, 347, 1905), E]], iS: [290, 187, N], iR: [402, 370, S], by: [[214, 187], [214, 255], [368, 255], [368, 370]], bv: [368, 312], bv2: E, st: [335, 187], pS: [378, 187, S], tS: [412, 187, S], pR: [434, 370, S], tR: [458, 370, S], hS: [452, 187], hR: [520, 296] });
  unitAt('DH2-02', 2, 14, 4, D65, 3, b2, { box: [522, 1195, 723, 1768], front: W, eye: westish, S: [[212, 1112], [561, 1112], [561, 1222]], R: [[347, 1293], [588, 1293], [588, 1222]], vS: [[1, 212, 1536, E], [3, 212, 904, E]], vR: [[1, 347, 1615, E], [3, 347, 855, E]], iS: [394, 1112, N], iR: [430, 1293, S], by: [[271, 1112], [271, 1173], [384, 1173], [384, 1293]], bv: [384, 1234], bv2: E, st: [452, 1112], pS: [525, 1112, N], tS: [496, 1112, N], pR: [470, 1293, S], tR: [500, 1293, S], hS: [561, 1168], hR: [548, 1293] });
  unitAt('DH2-01', 2, 15, 3, D65, 3, b2, { box: [522, 371, 723, 944], front: W, eye: westish, S: [[212, 293], [561, 293], [561, 398]], R: [[347, 476], [588, 476], [588, 398]], vS: [[1, 212, 723, E], [3, ...inA(b1, 1349, 866), E]], vR: [[1, 347, 634, E], [3, ...inA(b1, 1453, 760), E]], iS: [396, 293, N], iR: [432, 476, S], by: [[275, 293], [275, 337], [387, 337], [387, 476]], bv: [387, 407], bv2: E, st: [455, 293], pS: [526, 293, N], tS: [500, 293, N], pR: [473, 476, S], tR: [502, 476, S], hS: [561, 345], hR: [548, 476] });
  unitAt('LV-B-02', 2, 16, 1, D50, 2, b1, { box: [1115, 338, 1434, 500], front: N, eye: [[-150, 52], [-150, 58]], S: [[978, 756], [978, 366], [1413, 366]], R: [[1046, 673], [1046, 445], [1413, 445], [1413, 387]], vS: [[1, 1166, 756, S], [3, 930, 756, S]], vR: [[1, 1151, 673, N], [3, 955, 673, N]], iS: [978, 485, W], iR: [1046, 505, E], by: [[978, 595], [1046, 595]], bv: [1012, 595], bv2: N, st: [978, 425], pS: [978, 392, W], tS: [1021, 366, N], pR: [1098, 445, S], tR: [1072, 445, S], hS: [1363, 366], hR: [1340, 445] });
  unitAt('LV-B-01', 2, 17, 2, D50, 2, b1, { box: [1497, 338, 1815, 500], front: N, eye: [[-128, 50], [-120, 56]], S: [[760, 756], [760, 225], [1796, 225], [1796, 366]], R: [[822, 673], [822, 309], [1732, 309], [1732, 414], [1796, 414], [1796, 387]], vS: [[1, 831, 756, S], [3, 624, 756, S]], vR: [[1, 875, 673, N], [3, 610, 673, N]], iS: [760, 436, W], iR: [822, 432, E], by: [[760, 604], [822, 604]], bv: [791, 604], bv2: N, st: [760, 362], pS: [1734, 225, N], tS: [1684, 225, N], pR: [1690, 309, N], tR: [1630, 309, N], hS: [1796, 293], hR: [1732, 360] });
  function inA(from, x, z) { const p = from(x, z); return [{ at: p }, 0]; }

  ringArrows(); const out = { bins, groups: units, caps }; bins = keep; FLOORED = 0; LAYER = ''; return out;
}

/* ================================================================== cables
   What is joined comes from the feeder list. The way through the building is ours: runs along the building (z) lie on one level, runs across it (x) on a second
   level above, and every run has a lane of its own. So no cable touches another one: test_cables.js measures every pair. */
const BOARDS = {   // x0, x1, z0, z1, height. Places read from the approved power layout, SD-ELEC-009 Rev 01
  'MDB-WC-A': [-24.67, -16.26, 11.86, 13.1, 2.2], 'USMDB-WC-IT-A': [-22.86, -18.23, 10.05, 10.7, 2.2], 'USMDB-WC-ME-A': [-24.8, -21.75, 14.43, 15.0, 2.1], 'UPS-WC-ME-A': [-15.58, -14.7, 10.08, 11.04, 2], 'UPS-WC-IT-A': [-14.5, -12.66, 9.98, 11.04, 2],
  'MDB-WC-B': [16.5, 24.9, 12.0, 13.26, 2.2], 'USMDB-WC-IT-B': [19.19, 23.8, 10.3, 10.95, 2.2], 'USMDB-WC-ME-B': [21.9, 24.95, 14.5, 15.07, 2.1], 'UPS-WC-IT-B': [12.6, 14.45, 10.1, 11.1, 2], 'UPS-WC-ME-B': [14.76, 15.6, 10.2, 11.1, 2] };
const PANELS = { 'DB-WC-CRIT-A': [-19.2, 41.5, 1], 'DB-WC-CRIT-B': [18.5, 41.5, 1], 'DB-WC-STG-A': [-8.6, 39.3, -2], 'DB-WC-STG-B': [-10.2, 38.7, 1], 'DB-WC-L&P-A': [-10.2, 24.05, -1], 'DB-WC-L&P-B': [10.2, 24.05, -1] };      // x, z, the way the door looks. The lighting panels: SD-ELEC-008
const RISE = 5.3, SINK = -.9, ROWAT = [22.245, 19.255], TPRACK = { x0: 16.86, n: 9, w: .583, z: 42.89, d: 1.0 };      // racks of the third party rooms: SD-ELEC-008
const track = (x, y, z) => { const p = [[x, y, z]], to = (i, v) => { const q = [...p[p.length - 1]]; if (Math.abs(q[i] - v) > 1e-6) { q[i] = v; p.push(q); } return o; }, o = { x: v => to(0, v), y: v => to(1, v), z: v => to(2, v), p }; return o; };
const laneFrom = (at, dir, gap) => { let last = null; return r => { if (last !== null) at += dir * (last + r + gap); last = r; return at; }; };
const ROWS = [[16.985, 12], [27.775, 13]], EVERY = .8;       // the racks of a data hall along z: where a pod starts and how many racks follow
function cableWays(cables, unit, lv) {                        // unit: tag of a machine -> its box on the first floor. lv: the level to work out
  const out = [], size = { 'MDB-WC-A>MDB-WC-B': 'Busbar', ...Object.fromEntries(cables.map(c => [c[0] + '>' + c[1], c[2]])) }, rad = (f, t) => { const s = size[f + '>' + t] || ''; return /Busbar/.test(s) ? .075 : /240|300/.test(s) ? .055 : .042; };
  const put = (floor, from, to, parts, ends = [], drops = [], dot = null) => { if (floor === lv) out.push({ floor, from, to, side: /B(-01)?$/.test(from) ? 1 : -1, r: rad(from, to) * (floor ? 1 : 1.6), bar: /Busbar/.test(size[from + '>' + to] || ''), parts: parts.map(p => p.p || p), ends, drops, dot }); };      // drops: thin leads from a busbar to each rack. dot: where its label points

  /* first floor */
  const Y1 = FL + 2.62, Y2 = Y1 + .30, YB = FL + 2.46, PT = FL + 1.8, bridge = [laneFrom(27.1, -1, .045), laneFrom(27.5, 1, .045)], far = [laneFrom(12.52, -1, .055), laneFrom(12.52, -1, .055)], upAt = [[15.9, 16.3], [15.9, 16.3]].map(a => () => a.shift());
  const leads = (Q, x, dz) => ROWS.flatMap(([z, k]) => [...Array(k)].map((_, e) => [[x, Y1 - .07, z + (e + .5) * EVERY + dz], [x, FL + 2, z + (e + .5) * EVERY + dz]])), taps = (Q, zb, d) => [...Array(TPRACK.n)].map((_, e) => { const x = Q * (TPRACK.x0 + (e + .5) * TPRACK.w); return [[x, YB, zb], [x, YB, zb + d * .16], [x, FL + 2, zb + d * .16]]; });
  if (lv === 1) [-1, 1].forEach((q, i) => {
    const s = 'AB'[i], o = 'BA'[i], n = i + 1, m = 2 - i, X = v => q * v, B = k => { const b = BOARDS[k + s], v0 = Math.min(Math.abs(b[0]), Math.abs(b[1])); return { v0, z0: b[2], z1: b[3], z: (b[2] + b[3]) / 2, top: FL + .02 + b[4] }; }, MDB = B('MDB-WC-'), IT = B('USMDB-WC-IT-'), ME = B('USMDB-WC-ME-'), UI = B('UPS-WC-IT-'), UM = B('UPS-WC-ME-');
    const tM = 'MDB-WC-' + s, tI = 'USMDB-WC-IT-' + s, tE = 'USMDB-WC-ME-' + s, box = t => { const b = unit(t); return { x: (b[0][0] + b[1][0]) / 2, z: (b[0][2] + b[1][2]) / 2, top: b[1][1], w: b[1][2] - b[0][2], l: b[1][0] - b[0][0] }; };
    const crah = (t, w, mine) => { const b = box(t), k = /DH/.test(t) ? .4 : b.w > b.l ? .2 : .12; return w.z(b.z + (mine || /TPR/.test(t) ? -k : k)).y(Y2).x(b.x).y(b.top); };
    const trunk = laneFrom(16.05, -1, .06), hall = bridge[i](.075);      // the lanes along the corridor, from the units inwards; and the lane of the busbar to the other hall, between its two rows of racks
    const cross = (from, to, w) => {      // over the bridge to the other side, and there to its machine
      const r = rad(from, to), zb = /^BD-/.test(to) ? hall : bridge[i](r); w.z(zb).y(Y2); const Q = -q, j = 1 - i;
      if (/^BD-/.test(to)) { const [a, b] = ROWAT.map(v => v - .18); w.x(Q * a).y(Y1); return put(1, from, to, [w, track(Q * b, Y2, zb).y(Y1), track(Q * a, Y1, 17.45).z(38.1), track(Q * b, Y1, 17.45).z(38.1)], [], [...leads(Q, Q * a, .12), ...leads(Q, Q * b, .12)]); }
      const fv = Q * far[j](r); w.x(fv).y(Y1); if (/^MDB-/.test(to)) { const b = BOARDS[to]; return put(1, from, to, [w.z(13.30).y(Y2).x(Q * 19.75).y(Y1).z((b[2] + b[3]) / 2).y(FL + .02 + b[4])]); }
      if (/^(CH|CHWP)-/.test(to)) { w.z(upAt[j]()).y(RISE); return put(1, from, to, [w], [[w.p[w.p.length - 1], 1]]); }
      if (/^GUI-/.test(to)) return put(1, from, to, [w.z(43.78).y(Y2).x(Q * 22.62).y(Y1).z(TPRACK.z + .53).y(YB).x(Q * (TPRACK.x0 - .05))], [], taps(Q, TPRACK.z + .53, -1));
      if (/^DB-/.test(to)) { const [x, z] = PANELS[to]; return put(1, from, to, [w.z(z).y(Y2).x(x).y(PT)]); }
      put(1, from, to, [crah(to, w, 0)]);
    };

    /* cooling board: a lane along the wall for each cable, then the corridor */
    const mine = [...[1, 2, 3, 4, 5].map(k => `CRAH-WC-DH${n}-0${k}`), 'DB-WC-CRIT-' + s, `CRAH-WC-TPR${n}-01`, ...(i ? [] : ['DB-WC-STG-A']), ...[1, 2, 3, 4, 5].map(k => `CRAH-WC-DH${m}-0${k}`), `CRAH-WC-LV-${o}-02`, `CRAH-WC-TPR${m}-02`, `CHWP-WC-0${m}${s}`, ...(i ? ['DB-WC-STG-B'] : [])], T = {}; for (const t of mine) T[t] = trunk(rad(tE, t));
    const wall = laneFrom(15.32, 1, .06), order = [`CRAH-WC-LV-${s}-01`, ...[...mine].reverse()], straight = [`CHWP-WC-0${n}${s}`, 'PU-WC-0' + n, 'DB-WC-ODU-' + s, ...(i ? ['EF-RF-BT-03'] : ['EF-RF-BT-01', 'EF-RF-BT-02'])], at = laneFrom(ROWAT[0] + .345, 1, .021);
    for (const t of order) {
      const r = rad(tE, t), v = at(r), zl = wall(r), w = track(X(v), ME.top, ME.z).y(Y1).z(zl).y(Y2); if (/LV-/.test(t) && !T[t]) { const b = box(t); w.x(b.x + q * .2).y(Y1).z(b.z).y(b.top); put(1, tE, t, [w]); continue; }
      w.x(X(T[t])).y(Y1); const own = new RegExp(`DH${n}-|TPR${n}-01`).test(t); if (own) put(1, tE, t, [crah(t, w, 1)]); else if (/CRIT|STG-A/.test(t)) { const [x, z] = PANELS[t]; put(1, tE, t, [w.z(z).y(Y2).x(x).y(PT)]); } else cross(tE, t, w);
    }
    for (const t of straight) { const w = track(X(at(rad(tE, t))), ME.top, ME.z).y(RISE); put(1, tE, t, [w], [[w.p[1], 1]]); }

    /* the board for the racks: busbars straight over the rows of its own hall, the others over the corridor */
    const north = laneFrom(13.46, 1, .06), iz = IT.z, wayOut = (from, v, z0, top, t) => { const r = rad(from, t), zl = north(r), tv = trunk(r); return track(X(v), top, z0).y(Y1).z(zl).y(Y2).x(X(tv)).y(Y1); };
    put(1, tI, `BD-WC-DH${n}-${s}`, ROWAT.map(v => track(X(v + .18), IT.top, iz).y(Y1).z(38.1)), [], ROWAT.flatMap(v => leads(q, X(v + .18), -.12)));
    put(1, tI, `GUI-TPR${n}-${s}`, [wayOut(tI, 21.0, iz, IT.top, `GUI-TPR${n}-${s}`).z(42.02).y(Y2).x(X(22.62)).y(Y1).z(TPRACK.z - .53).y(YB).x(X(TPRACK.x0 - .05))], [], taps(q, TPRACK.z - .53, 1));
    cross(tI, `GUI-TPR${m}-${s}`, wayOut(tI, 21.3, iz, IT.top, `GUI-TPR${m}-${s}`)); cross(tM, 'CH-WC-0' + m, wayOut(tM, 17.95, MDB.z, MDB.top, 'CH-WC-0' + m)); cross(tI, `BD-WC-DH${m}-${s}`, wayOut(tI, 20.55, iz, IT.top, `BD-WC-DH${m}-${s}`));
    { const t = 'DB-WC-L&P-' + s, [x, z] = PANELS[t]; put(1, tM, t, [wayOut(tM, 18.3, MDB.z, MDB.top, t).z(z).y(Y2).x(x).y(PT)]); } if (!i) cross(tM, 'MDB-WC-B', wayOut(tM, 19.75, MDB.z, MDB.top, 'MDB-WC-B'));      // the tie between the two main boards

    /* main board and the two UPS */
    const Z = [0, 1, 2, 3, 4].map(k => UI.z0 + .12 + .19 * k); { const w = track(X(18.75), MDB.top, MDB.z).y(RISE); put(1, tM, 'CH-WC-0' + n, [w], [[w.p[1], 1]]); }
    put(1, tM, 'UPS-WC-IT-' + s, [track(X(17.0), MDB.top, MDB.z).y(Y1).z(Z[0]).y(Y2).x(X(UI.v0 + 1.2)).y(UI.top), track(X(17.35), MDB.top, MDB.z).y(Y1).z(Z[3]).y(Y2).x(X(UI.v0 + 1.55)).y(UI.top)]);
    put(1, tM, 'UPS-WC-ME-' + s, [track(X(16.65), MDB.top, MDB.z).y(Y1).z(Z[2]).y(Y2).x(X(UM.v0 + .42)).y(UM.top)]); put(1, tM, tI, [track(X(20.0), MDB.top, MDB.z).y(Y1).z(iz).y(IT.top)]);
    put(1, 'UPS-WC-IT-' + s, tI, [track(X(UI.v0 + .55), UI.top, Z[1]).y(Y2).x(X(IT.v0 + .1)).y(IT.top)]); put(1, 'UPS-WC-ME-' + s, tE, [track(X(UM.v0 + .62), UM.top, Z[4]).y(Y2).x(X(ME.v0 + .12)).y(Y1).z(ME.z).y(ME.top)]);
    const front = MDB.z1 + .16; for (const [t, v] of [['TX-WC-', 22.6], ['GMDB-WC-', 21.6]]) put(1, t + s, tM, [track(X(v), SINK, front).y(1.55).z(MDB.z1 - .04)], [[[X(v), SINK, front], 0]]);
    put(1, tM, 'DB-WC-AUX-' + s, [track(X(20.6), 1.25, MDB.z1 - .04).z(front).y(SINK)], [[[X(20.6), SINK, front], -1]]); for (const [u, t, v] of [[UI, 'UPS-WC-IT-', UI.v0 + .9], [UM, 'UPS-WC-ME-', UM.v0 + .42]]) put(1, 'Batteries ' + s, t + s, [track(X(v), SINK, u.z1 + .13).y(1.3).z(u.z1 - .04)], [[[X(v), SINK, u.z1 + .13], 0]]);

  });

  /* roof: up through the slab behind the breakers, over the steel to the machines */
  if (!lv) [-1, 1].forEach((q, i) => {
    const s = 'AB'[i], o = 'BA'[i], n = i + 1, X = v => q * v, tE = 'USMDB-WC-ME-' + s, c = CH[i], cv = Math.abs(c.x), cz = c.z - LEN, bz = i ? 11.39 : 11.31, [vo, vi] = i ? [23.11, 19.16] : [23.27, 18.7], rz = 10.45, DN = -.35;
    for (const [L, v, d, dz] of [[s, vo, -.3, .42], [o, vi, .3, .62]]) put(0, 'MDB-WC-' + L, 'CH-WC-0' + n, [track(X(v), DN, rz).y(1.35).z(bz - .19), track(X(v + d), 1.3, bz + .19).z(bz + dz).y(DECK + .1).x(X(cv - Math.sign(d) * .5)).z(cz - .2).y(1.55).z(cz + .02)], [], [], [X(v), DECK + 1.47, bz]);
    PUMPS.slice(i * 2, i * 2 + 2).forEach(([p], k) => { const L = 'AB'[k], pv = Math.abs(p[0]); put(0, 'USMDB-WC-ME-' + L, `CHWP-WC-0${n}${L}`, [track(X(24.74 + k * .2), DN, rz + .3).y(.3).z(p[2]).x(X(pv + .66)).y(PY + .84).x(X(pv + .16))]); });
    { const f = i ? b : a, U = f(i ? 427 : 714, 312), uv = Math.abs(U[0]), od = i ? 14.95 : 14.9; put(0, tE, 'PU-WC-0' + n, [track(X(15.8), DN, rz).y(.25).z(U[2] - .85).y(1.72).x(X(uv)).z(U[2] - .37)]); put(0, tE, 'DB-WC-ODU-' + s, [track(X(od + .2), DN, rz).y(1.3).z(10.96)]);
      (i ? [396, 299, 202] : [737, 834, 931]).forEach((x, k) => { const p = f(x, 71), z = 11.74 - k * .17; put(0, 'DB-WC-ODU-' + s, `VRF-WC-${s}${k + 1}`, [track(X(od + .3 - k * .2), 1.0, 11.24).z(z).y(.1).x(p[0]).z(p[2] - .36)]); }); }
  });

  /* ground floor: generator, its board, up to the main board; and down again to the two panels of this room */
  for (const [s, zg, zu, ax, az] of [['A', 15.24, 17.1, -8.57, 18.9], ['B', 23.4, 21.2, -14.3, 10.97]]) {
    put(2, 'GEN-WC-' + s, 'GMDB-WC-' + s, [track(-13.72, 1.6, s === 'A' ? zg : 23.87).x(-13.4).y(2.9).z(zg).x(-8.97).y(2.18)]); put(2, 'GMDB-WC-' + s, 'MDB-WC-' + s, [track(-8.97, 2.18, zu).y(4.5)], [[[-8.97, 4.5, zu], 1]]);
    put(2, 'MDB-WC-' + s, 'DB-WC-AUX-' + s, [track(ax, 4.5, az).y(1.88)], [[[ax, 4.5, az], 0]]); put(2, 'DB-WC-AUX-' + s, `FPCP-WC-${s}-01`, [track(ax, .82, az + (s === 'A' ? .2 : 0)).y(-.8)], [[[ax, -.8, az + (s === 'A' ? .2 : 0)], -1]]);
  }

  /* basement: transformers up to the main boards, batteries up to the UPS, fuel panels to their pumps */
  for (const [s, x] of [['A', -4.7], ['B', -.45]]) put(3, 'TX-WC-' + s, 'MDB-WC-' + s, [track(x, 1.93, 46.0).y(3.9)], [[[x, 3.9, 46.0], 1]]);
  for (const [s, x0, x1] of [['A', -15.5, -11.1], ['B', 12.6, 17.0]]) { put(3, 'Batteries ' + s, 'UPS-WC-IT-' + s, [track(x1 - .5, 1.88, 21.2).y(3.6)], [[[x1 - .5, 3.6, 21.2], 1]]); put(3, 'Batteries ' + s, 'UPS-WC-ME-' + s, [track(x0 + .5, 1.88, 19.95).y(3.6)], [[[x0 + .5, 3.6, 19.95], 1]]); }
  [['A', 9.65, [6.4, 7.2]], ['B', 10.4, [8.3, 9.1]]].forEach(([s, z, P], i) => {
    put(3, 'DB-WC-AUX-' + s, `FPCP-WC-${s}-01`, [track(-20.05, 3.6, z).y(1.88)], [[[-20.05, 3.6, z], 0]]);
    P.forEach((zp, k) => { const lane = -20.9 - (i * 2 + (1 - k)) * .2; put(3, `FPCP-WC-${s}-01`, `FU-SP-0${k + 1}${s}`, [track(-20.05, 1.88, z + (k ? .2 : -.2)).y(2.2 + .0).x(lane).y(2.5).z(zp + .02).y(2.2).x(-21.92).y(.64)]); });
  });
  return out;
}

/* ============================================================ three.js scene */
const phone = Math.min(innerWidth, innerHeight) < 560;
const renderer = new THREE.WebGLRenderer({ canvas, antialias: true, alpha: true, powerPreference: 'high-performance' });
renderer.outputEncoding = THREE.sRGBEncoding; renderer.toneMapping = THREE.ACESFilmicToneMapping; renderer.toneMappingExposure = .86;
renderer.shadowMap.enabled = true; renderer.shadowMap.type = THREE.PCFSoftShadowMap; renderer.shadowMap.autoUpdate = false;
let ratio = Math.min(devicePixelRatio || 1, phone ? 2 : 1.75);
const scene = new THREE.Scene(), camera = new THREE.PerspectiveCamera(28, 1, .5, 260);
const C = h => new THREE.Color(h).convertSRGBToLinear();

/* sky used only for reflections and soft light */
{
  const env = new THREE.Scene(), g = new THREE.SphereGeometry(40, 32, 24), col = [], p = g.attributes.position, top = C('#5f86b0'), hor = C('#b9c9d6'), low = C('#3b4045');
  for (let i = 0; i < p.count; i++) { const h = p.getY(i) / 40, c = h > 0 ? hor.clone().lerp(top, Math.pow(h, .55)) : hor.clone().lerp(low, Math.min(1, -h * 5)); col.push(c.r, c.g, c.b); }
  g.setAttribute('color', new THREE.Float32BufferAttribute(col, 3));
  env.add(new THREE.Mesh(g, new THREE.MeshBasicMaterial({ vertexColors: true, side: THREE.BackSide })));
  const lamp = (x, y, z, w, h, k) => { const m = new THREE.Mesh(new THREE.PlaneGeometry(w, h), new THREE.MeshBasicMaterial({ side: THREE.DoubleSide })); m.material.color.setScalar(k); m.position.set(x, y, z); m.lookAt(0, 0, 0); env.add(m); };
  lamp(16, 20, 12, 12, 7, 9); lamp(-6, 24, 14, 26, 3.4, 5); lamp(-18, 12, -14, 10, 8, 2.4);
  const pm = new THREE.PMREMGenerator(renderer); scene.environment = pm.fromScene(env, .02).texture; pm.dispose();
}
const sun = new THREE.DirectionalLight(C('#fff0da'), 2.5);
sun.position.set(14, 42, 58); sun.target.position.set(0, 0, 27); sun.castShadow = true;
Object.assign(sun.shadow.camera, { left: -31, right: 31, top: 20, bottom: -20, near: 20, far: 95 });
sun.shadow.mapSize.set(4096, phone ? 2048 : 4096); sun.shadow.bias = -.0006; sun.shadow.normalBias = .03;
const rim = new THREE.DirectionalLight(C('#c4d9f2'), .62); rim.position.set(-20, 14, -30); scene.add(sun, sun.target, rim);

/* drawn textures */
const tex = (w, h, draw, o = {}) => { const c = document.createElement('canvas'); c.width = w; c.height = h; draw(c.getContext('2d'), w, h); const t = new THREE.CanvasTexture(c); t.wrapS = t.wrapT = THREE.RepeatWrapping; t.anisotropy = 8; t.encoding = THREE.sRGBEncoding; Object.assign(t, o); return t; };
let seed = 7; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
const roofT = tex(1024, 1024, (g, w, h) => {
  g.fillStyle = '#8f928f'; g.fillRect(0, 0, w, h);
  for (let i = 0; i < 2600; i++) { const r = 3 + rnd() * 26; g.fillStyle = `rgba(${rnd() < .5 ? '255,255,250' : '70,74,78'},${.008 + rnd() * .016})`; g.beginPath(); g.arc(rnd() * w, rnd() * h, r, 0, 7); g.fill(); }
  for (let i = 0; i < 9000; i++) { g.fillStyle = `rgba(${rnd() < .5 ? '255,255,255' : '50,52,55'},.10)`; g.fillRect(rnd() * w, rnd() * h, 1.6, 1.6); }
  g.strokeStyle = 'rgba(60,64,68,.42)'; g.lineWidth = 4; for (const k of [0, .5]) { g.beginPath(); g.moveTo(k * w + 2, 0); g.lineTo(k * w + 2, h); g.moveTo(0, k * h + 2); g.lineTo(w, k * h + 2); g.stroke(); }
}); roofT.repeat.set(1 / 2.4, 1 / 2.4);
const grateT = tex(1024, 768, (g, w, h) => {
  g.fillStyle = '#2b3136'; g.fillRect(0, 0, w, h); g.fillStyle = '#8d979f'; for (let i = 0; i < 36; i++) g.fillRect(0, i * h / 36 + 4, w, 8); g.fillStyle = '#7d878f'; for (let i = 0; i < 12; i++) g.fillRect(i * w / 12 + 30, 0, 9, h);
  g.strokeStyle = '#a5aeb5'; g.lineWidth = 16; g.strokeRect(0, 0, w, h);
}); grateT.repeat.set(1 / 1.2, 1 / .9);
const checkT = tex(256, 256, (g, w) => {                      // raised bars, turned 90 degrees from one to the next
  g.fillStyle = '#8b949b'; g.fillRect(0, 0, w, w); const c = w / 4; g.lineCap = 'round';
  for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) { const s = (i + j) % 2 ? 1 : -1, x = (i + .5) * c, y = (j + .5) * c; for (const [o, k, l] of [[3, '#5c656c', 11], [0, '#cdd4d9', 9]]) { g.strokeStyle = k; g.lineWidth = l; g.beginPath(); g.moveTo(x - 19, y - 19 * s + o); g.lineTo(x + 19, y + 19 * s + o); g.stroke(); } }
}); checkT.repeat.set(1 / .32, 1 / .32);
const coilT = tex(256, 256, (g, w, h) => { g.fillStyle = '#23272b'; g.fillRect(0, 0, w, h); for (let i = 0; i < 64; i++) { g.fillStyle = i % 2 ? '#14171a' : '#30363b'; g.fillRect(i * 4, 0, 3, h); } g.fillStyle = '#4b535a'; for (let i = 0; i < 16; i++) g.fillRect(0, i * 16, w, 3); }); coilT.repeat.set(2.6, 2.6);
const plateT = tex(512, 512, (g, w, h) => {
  const X = s => (s + .635) / 1.27 * w, Y = t => t / (vT - vB) * h;
  g.fillStyle = '#fff'; g.fillRect(0, 0, w, h);
  for (const s of [-1, 1]) {
    const q = [[.45, .13], [.17, .13], [.17, .37], [.375, .43]];
    g.beginPath(); q.forEach(([a, b], i) => g[i ? 'lineTo' : 'moveTo'](X(a * s), Y(b))); g.closePath(); g.fillStyle = '#f1f1ee'; g.fill(); g.strokeStyle = '#8b8a80'; g.lineWidth = 3; g.stroke();
    g.fillStyle = '#77766e'; for (const [a, b] of [[.42, .15], [.19, .15], [.19, .355], [.365, .405], [.12, .55], [.10, .95]]) { g.beginPath(); g.arc(X(a * s), Y(b), 3, 0, 7); g.fill(); }
  }
  const s = g.createLinearGradient(0, 0, 0, h); s.addColorStop(0, 'rgba(0,0,0,.18)'); s.addColorStop(.08, 'rgba(0,0,0,0)'); g.fillStyle = s; g.fillRect(0, 0, w, h);
});
const guardT = tex(512, 512, (g, w) => {
  const c = w / 2; g.strokeStyle = '#14171a'; for (let r = .15; r < 1; r += .0607) { g.lineWidth = 3.2; g.beginPath(); g.arc(c, c, r * c, 0, 7); g.stroke(); }
  g.lineWidth = 5; for (let i = 0; i < 8; i++) { const a = i / 8 * 2 * Math.PI; g.beginPath(); g.moveTo(c + Math.cos(a) * c * .15, c + Math.sin(a) * c * .15); g.lineTo(c + Math.cos(a) * c, c + Math.sin(a) * c); g.stroke(); }
});
const arrowT = tex(128, 256, (g, w, h) => {
  g.lineCap = 'round'; g.lineJoin = 'round'; g.strokeStyle = '#fff'; g.lineWidth = 17; g.beginPath(); g.moveTo(w * .22, h * .56); g.lineTo(w * .5, h * .38); g.lineTo(w * .78, h * .56); g.stroke();
});
const dotT = tex(128, 256, (g, w, h) => { g.fillStyle = '#fff'; for (const y of [.25, .75]) { g.beginPath(); g.ellipse(w / 2, h * y, w * .125, h * .029, 0, 0, 7); g.fill(); } });      // round on the pipe
const tagTs = [['CH-WC-01', '3x7cznj 20d4kzl 2vpmlwd 2vjxwf1 2vqxmxp 20islz5 3xbl6yn i6z9c 2xjetto 53lkkt 2795no6 1i27h7j 1vql1rv mbrj2f 1ne8j4y 2hav4y4 3hkl4tt 25tr9t9 2rmiqr8 1t90s8v 1c4gr7f 3umjpqh 2c5osv2 225vlvo 2rc7t9s actn9 3x4lpau 20fyi3i 2vj4vzt 2vjt1gb 2vozm24 20e61wc 3xh2aqy'], ['CH-WC-02', '3xdgkfz 20hkugx 2vmv13x 2v9og9p 2vqhkyl 20bsjsx 3xbl6yn 3lurk 2gjc0pj 2qjhu70 2i456xr tluoyv 32j96n4 1vodiuc 17g50w 2cyze7x 32cl8fs 91iclx 2dhwd2n 6rnyu4 3e2klrd 3psc03c 2iuhlxz 2ldkqf0 3xcfwfv f9ogm 3xcg6z8 20nn38f 2vq0ws0 2vr5sbn 2vfiv1z 209356n 3xdl308']].map(([name, code]) => {
  const t = tex(1400, 270, () => {}), go = () => {
    const g = t.image.getContext('2d'), rows = code.split(' ');
    g.fillStyle = '#fff'; g.fillRect(0, 0, 1400, 270); g.fillStyle = '#bfbfbf'; g.fillRect(0, 0, 90, 270); g.fillStyle = '#4a4a4a'; g.beginPath(); g.arc(45, 97, 17, 0, 7); g.fill();
    g.fillStyle = '#000'; g.textAlign = 'center'; g.font = '700 30px "IBM Plex Sans",Arial,sans-serif'; g.fillText('CH', 45, 235); g.font = '700 124px "IBM Plex Sans",Arial,sans-serif'; g.fillText(name, 610, 178);
    rows.forEach((r, y) => { let n = 0; for (const ch of r) n = n * 36 + parseInt(ch, 36); for (let x = 32; x >= 0; x--) { if (n % 2) g.fillRect(1146 + x * 6.6, 26 + y * 6.6, 6.8, 6.8); n = Math.floor(n / 2); } });
    t.needsUpdate = true;
  }; go(); if (document.fonts) document.fonts.load('700 124px "IBM Plex Sans"', name).then(go).catch(() => {}); return t;
});

/* the two levels: 0 = roof, 1 = first floor (built when it is first opened) */
let level = 0, world = new THREE.Group(); const levels = [world]; scene.add(world);
/* one picture at a time: 'c' = Cooling, 'p' = Power. An address that starts with power opens the second one. */
const asked = id => { const m = options.power && /^power(?:-(.+))?$/i.exec(String(id || '')); return m ? ['p', m[1] || ''] : ['', String(id || '')]; };
let mode = asked(options.start)[0] || 'c';
const into = l => { if (!l) return world; const L = world.userData; if (!L[l]) { L[l] = new THREE.Group(); L[l].visible = l === mode; world.add(L[l]); } return L[l]; }, kind = k => /^[cp]~/.test(k) ? [k[0], k.slice(2)] : ['', k];      // the part of a level that belongs to one picture

/* materials */
const S = (color, rough, metal, o = {}) => new THREE.MeshStandardMaterial({ color: C(color), roughness: rough, metalness: metal, ...o });
const PAINT = '#bbbab0';
const mats = {
  board: S('#d9ddd8', .5, .1), boardDoor: S('#c6ccc8', .45, .12), upsm: S('#3c4650', .5, .15), engine: S('#3f7a5d', .5, .15), genend: S('#d9b23a', .5, .1), fuel: S('#9a7a5c', .55, .25), fueltank: S('#6f7f7a', .5, .4), battery: S('#4a5560', .55, .1), trafo: S('#8d6a4c', .55, .15), mass: S('#5c7488', .8, 0, { transparent: true, opacity: .2, depthWrite: false }), massline: S('#dfe8ee', .7, 0), ground: S('#4a5a40', .95, 0), pave: S('#4a5259', .95, 0), pit: S('#6b7378', .95, 0),
  roof: S('#ffffff', .95, 0, { map: roofT }), conc: S('#a9aaa6', .95, 0), steel: S('#6f7d89', .48, .35), checker: S('#ffffff', .40, .55, { map: checkT }), grate: S('#ffffff', .62, .35, { map: grateT }), rail: S('#b9c3ca', .34, .75),
  glass: S('#4c5f6e', .7, 0, { transparent: true, opacity: .58, depthWrite: false }), leaf: S('#58b9ff', .35, 0, { transparent: true, opacity: .5, depthWrite: false, emissive: C('#0d3a5c') }), cap: S('#f1f5f8', .7, 0, { transparent: true, opacity: .95 }), column: S('#b4bbc0', .9, 0),
  rack: S('#2f3a45', .5, .2), rackDoor: S('#34404b', .5, .2), led: S('#59e08a', .4, 0, { emissive: C('#1fae5b') }), aisle: S('#8fd0ff', .25, 0, { transparent: true, opacity: .24, depthWrite: false }),
  crah: S('#33383d', .5, .2), crahDoor: S('#3d4349', .42, .2), filter: S('#1a1d20', .9, 0), lamp: S('#49d17c', .4, 0, { emissive: C('#1f9d52') }), slab: S('#4d565e', .95, 0), curb: S('#aeb6bc', .8, 0),
  brass: S('#c39a4a', .34, .75), vgrey: S('#8c9398', .42, .25), casting: S('#4b5258', .5, .25), drive: S('#cfd3d2', .46, .05), yellow: S('#f2b61b', .5, 0), panel: S(PAINT, .46, .05), plate: S(PAINT, .46, .05, { map: plateT, side: THREE.DoubleSide }), coil: S('#ffffff', .7, .3, { map: coilT, side: THREE.DoubleSide }), inside: S('#0c0e10', 1, 0),
  dark: S('#1d2124', .5, .1), rubber: S('#17191b', .82, 0), spring: S('#a52a1e', .5, .1), zinc: S('#c3c9cd', .32, .85), white: S('#e9ecee', .4, 0), copper: S('#b86a3c', .35, .85), redbox: S('#d8261c', .4, 0), ins: S('#2a2d30', .95, 0),
  blue: S('#0c46ad', .16, .12), red: S('#d3201f', .16, .10), waterS: S('#3ea2ff', .2, 0, { emissive: C('#1668c8') }), waterR: S('#ff8a75', .2, 0, { emissive: C('#a02a1c') }),
  wall: S('#b9b4a8', .9, 0), wallTop: S('#9a9b97', .95, 0), door: S('#59656f', .5, .3), tank: S('#c4cacf', .30, .45), pump: S('#b3201b', .38, .1), vrf: S('#d5d4cc', .5, .05), breaker: S('#cfd3d5', .45, .1), dosing: S('#2f6db3', .5, 0), screen: S('#123a5c', .25, 0, { emissive: C('#1d6fae') }),
  fanNeck: S(PAINT, .46, .05), fanRing: S('#1a1d20', .5, .05), fanWell: S('#07090a', 1, 0), fanHub: S('#3a4147', .45, .3), blade: S('#6f7a83', .42, .25, { side: THREE.DoubleSide })
};
/* Cables. In use: a small light runs along them, from the source to the machine. Ready but not in use: the same colour, dark and still. No power: grey. */
const live = (color, glow) => { const m = S(color, .45, 0, { emissive: C(glow) }); m.defines.USE_UV = ''; m.onBeforeCompile = sh => { sh.uniforms.t = beat; sh.fragmentShader = 'uniform float t;\n' + sh.fragmentShader.replace('#include <emissivemap_fragment>', 'float q=fract(vUv.y*.28-t*.42); totalEmissiveRadiance+=vec3(1.,.94,.80)*smoothstep(0.,.06,q)*(1.-smoothstep(.06,.15,q))*.95;'); }; return m; }, beat = { value: 0 };
Object.assign(mats, { onA: live('#f58a2a', '#8a3c00'), onB: live('#a488ff', '#3d22a0'), waitA: S('#8f5a2c', .6, 0, { emissive: C('#2a1400') }), waitB: S('#625391', .6, 0, { emissive: C('#150c38') }), dead: S('#66717a', .7, 0) });
/* The arrows. Each stretch of pipe keeps its place in the pattern, its speed before and after the last change and its colour, so the water can slow down, turn round
   and start again. Where the water waits there are dots instead of arrows: they stay in place and glow slowly.
   s = seconds since the change, m = 1 in the impact check (pipes with still water turn grey), px = size of a screen pixel one metre away. */
const TURN = 1.3, water = { map: { value: arrowT }, rest: { value: dotT }, s: { value: 99 }, m: { value: 0 }, px: { value: .001 } }, FLOWS = [];
mats.flowS = mats.flowR = new THREE.ShaderMaterial({ transparent: true, depthWrite: false, uniforms: water,
  vertexShader: `attribute vec4 way; uniform float s; varying vec2 u; varying float a, c, b;
    void main(){ float T=${TURN.toFixed(2)}, k=clamp(s/T,0.,1.), e=k*k*(3.-2.*k), v=mix(way.y,way.z,e), p=way.x+way.y*s+(way.z-way.y)*(s<T?T*(k*k*k-.5*k*k*k*k):s-.5*T);
      u=vec2(uv.x,(v<0.?-1.:1.)*(uv.y-fract(p))); a=smoothstep(.05,.34,abs(v)); b=(1.-a)*(.52-.30*cos(s*1.9)); c=mix(mod(way.w,2.),floor(way.w*.5),e); gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.); }`,
  fragmentShader: `uniform sampler2D map, rest; uniform float m; varying vec2 u; varying float a, c, b;
    void main(){ float w=max(texture2D(map,u).a*a*.95,texture2D(rest,u).a*b*(1.-m)), g=(1.-a)*m*.72, o=w+g*(1.-w); if(o<.004) discard; gl_FragColor=vec4((mix(vec3(1.),vec3(1.,.82,.28),c)*w+vec3(.33,.39,.44)*g*(1.-w))/o,o); }` });
/* an amber edge round the pipes whose water changed direction or started, the same width on screen from near and from far */
mats.halo = new THREE.ShaderMaterial({ transparent: true, depthWrite: false, side: THREE.BackSide, uniforms: water,
  vertexShader: `attribute vec4 way; uniform float s, m, px; varying float c;
    void main(){ float k=clamp(s/${TURN.toFixed(2)},0.,1.); c=m*mix(mod(way.w,2.),floor(way.w*.5),k*k*(3.-2.*k)); vec4 v=modelViewMatrix*vec4(position,1.); v.xyz+=normalMatrix*normal*c*2.6*px*-v.z; gl_Position=projectionMatrix*v; }`,
  fragmentShader: `varying float c; void main(){ if(c<.01) discard; gl_FragColor=vec4(1.,.72,.14,c*.95); }` });
const geo = b => { const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(b.p, 3)); g.setAttribute('normal', new THREE.Float32BufferAttribute(b.n, 3)); g.setAttribute('uv', new THREE.Float32BufferAttribute(b.u, 2));
  if (b.w) { const way = new THREE.BufferAttribute(new Float32Array(b.w.length * 4), 4).setUsage(THREE.DynamicDrawUsage); g.setAttribute('way', way); FLOWS.push({ of: Uint16Array.from(b.w), way }); } return g; };
const many = new Set(['fanNeck', 'fanRing', 'fanWell', 'fanHub', 'blade']);
const halos = [];
const show = (key, g, mat, m4) => { const [l, k] = kind(key), m = new THREE.Mesh(g, mat || mats[k]); m.castShadow = !/^(flow|roof|tag|screen|sheet|slab|glass|cap|leaf|aisle|led|mass|ground|pave|pit)/.test(k); m.receiveShadow = !/^flow/.test(k); if (m4) m.matrix.copy(m4); m.matrixAutoUpdate = false; if (/^flow/.test(k)) { m.renderOrder = 2; const h = new THREE.Mesh(g, mats.halo); h.matrixAutoUpdate = false; h.renderOrder = 2; h.visible = false; halos.push(h); into(l).add(h); } if (k === 'glass' || k === 'leaf' || k === 'aisle' || k === 'mass') m.renderOrder = 4; if (k === 'cap') m.renderOrder = 5; into(l).add(m); };
for (const k in roofBins) show(k, geo(roofBins[k]));
const seat = CH.map(c => new THREE.Matrix4().set(0, 0, 1, c.x, 0, 1, 0, 0, -1, 0, 0, c.z, 0, 0, 0, 1)), M = new THREE.Matrix4(), V1 = new THREE.Vector3(), Q0 = new THREE.Quaternion(), inst = {};
for (const k in chBins) if (!many.has(k)) { const g = geo(chBins[k]); seat.forEach((m, i) => show(k, g, k === 'tag' ? new THREE.MeshStandardMaterial({ map: tagTs[i], roughness: .4 }) : mats[k], m)); }
const fans = []; CH.forEach(c => { for (let i = 0; i < 10; i++) for (const z of fanZ) fans.push([c.x + z, TOP, c.z - fanX(i), 1]); }); const big = fans.length; fans.push(...VRF_FANS);
const put = (t, a) => M.compose(V1.set(t[0], t[1], t[2]), Q0.setFromAxisAngle(new THREE.Vector3(0, 1, 0), a), new THREE.Vector3(t[3], t[3], t[3]));
for (const k of many) { const m = inst[k] = new THREE.InstancedMesh(geo(chBins[k]), mats[k], fans.length); m.castShadow = k === 'fanRing' || k === 'fanNeck'; m.receiveShadow = true; m.frustumCulled = false; fans.forEach((t, i) => m.setMatrixAt(i, put(t, 0))); world.add(m); }
{ const g = new THREE.CircleGeometry(.5, 32); g.rotateX(-Math.PI / 2); g.translate(0, .346, 0); const m = new THREE.InstancedMesh(g, new THREE.MeshStandardMaterial({ map: guardT, transparent: true, depthWrite: false, roughness: .5, side: THREE.DoubleSide }), fans.length); m.frustumCulled = false; fans.forEach((t, i) => m.setMatrixAt(i, put(t, 0))); m.renderOrder = 1; world.add(m); }
const run = [1, 1, 1], angle = [0, 0, 0], want = [1, 1, 1]; let spun = 0;      // chiller 1, chiller 2, the small units: how fast the fans turn now and what they are going to
const spin = t => { const d = Math.max(0, t - spun); spun = t; run.forEach((r, k) => { run[k] = r + Math.max(-d / 1.8, Math.min(d / 1.8, want[k] - r)); angle[k] += d * 7.4 * run[k]; }); fans.forEach((f, i) => inst.blade.setMatrixAt(i, put(f, -(angle[i < 20 ? 0 : i < big ? 1 : 2] + i * 1.7)))); inst.blade.instanceMatrix.needsUpdate = true; air.on.value.set(run[0], run[1]); };

/* levers of the hand valves: along the pipe when open, across it when closed */
const turns = LEVERS.map(() => 0), hands = []; let leverGeo = null;
function hang() {                                             // hangs the levers of one level in the picture
  if (!leverGeo) { const keep = bins; bins = {}; leverShape(); leverGeo = bins; bins = keep; }
  const list = LEVERS.map((l, i) => i).filter(i => LEVERS[i].floor === levels.indexOf(world)), meshes = Object.keys(leverGeo).map(k => { const m = new THREE.InstancedMesh(geo(leverGeo[k]), mats[k], list.length); m.castShadow = m.receiveShadow = true; m.frustumCulled = false; into('c').add(m); return m; }); hands.push({ list, meshes }); swing(hands[hands.length - 1]);
}
function swing(h) { h.list.forEach((l, i) => { const [o, x, y, z] = LEVERS[l].F, a = (turns[l] || 0) * Math.PI / 2, c = Math.cos(a), s = Math.sin(a), X = add(mul(x, c), z, -s), Z = add(mul(x, s), z, c); M.set(X[0], y[0], Z[0], o[0], X[1], y[1], Z[1], o[1], X[2], y[2], Z[2], o[2], 0, 0, 0, 1); for (const m of h.meshes) m.setMatrixAt(i, M); }); for (const m of h.meshes) m.instanceMatrix.needsUpdate = true; }
hang();

/* soft contact shadows, drawn once */
const shade = (x0, x1, z0, z1, y, blur, a) => {
  const W = x1 - x0 + 2 * blur, D = z1 - z0 + 2 * blur, k = 7, t = tex(Math.round(W * k), Math.round(D * k), (g, w, h) => { const im = g.createImageData(w, h), f = d => { const q = Math.min(1, Math.max(0, d / (2 * blur))); return q * q * (3 - 2 * q); }; for (let j = 0; j < h; j++) for (let i = 0; i < w; i++) im.data[(j * w + i) * 4 + 3] = 255 * a * f(Math.min(i, w - i) / k) * f(Math.min(j, h - j) / k); g.putImageData(im, 0, 0); });
  const m = new THREE.Mesh(new THREE.PlaneGeometry(W, D), new THREE.MeshBasicMaterial({ map: t, transparent: true, depthWrite: false, toneMapped: false })); m.rotation.x = -Math.PI / 2; m.position.set((x0 + x1) / 2, y, (z0 + z1) / 2); world.add(m);
};
for (const [x0, z0, x1, z1] of DECKS) shade(x0, x1, z0, z1, .006, .4, .42);
for (const c of CH) shade(c.x - HW, c.x + HW, c.z - LEN, c.z, .012, .3, .5);
for (const t of TANKS) shade(t.x - 1.05, t.x + 1.05, t.z - 4.2, t.z + 4.2, .012, .3, .5);
shade(-16.53, 16.5, 17.3, 27.51, .009, .7, .5);

/* air. Warm air: a soft rising column over every fan. Outside air: streaks pulled into the openings between the coils. */
const noiseT = tex(256, 256, (g, w, h) => {                   // soft vertical streaks that tile both ways
  g.fillStyle = '#000'; g.fillRect(0, 0, w, h); g.globalCompositeOperation = 'lighter';
  for (let i = 0; i < 150; i++) { const x = rnd() * w, y = rnd() * h, a = 5 + rnd() * 13, b = 34 + rnd() * 74, k = .10 + rnd() * .22; for (const dx of [-w, 0, w]) for (const dy of [-h, 0, h]) { g.save(); g.translate(x + dx, y + dy); g.scale(a, b); const r = g.createRadialGradient(0, 0, 0, 0, 0, 1); r.addColorStop(0, `rgba(255,255,255,${k})`); r.addColorStop(1, 'rgba(255,255,255,0)'); g.fillStyle = r; g.fillRect(-1, -1, 2, 2); g.restore(); } }
}, { encoding: THREE.LinearEncoding });
const air = { t: { value: 0 }, n: { value: noiseT }, on: { value: new THREE.Vector2(1, 1) } };      // on: a stopped chiller moves no air
{
  const R = 2.15, g = new THREE.CylinderGeometry(1, 1, 1, 36, 18, true); g.translate(0, .5, 0);
  const m = new THREE.ShaderMaterial({
    transparent: true, depthWrite: false, side: THREE.DoubleSide, uniforms: air,
    vertexShader: `uniform float t; uniform vec2 on; varying vec2 w; varying float h,e,l;
      void main(){ vec4 o=instanceMatrix*vec4(0.,0.,0.,1.); float id=o.x*1.7+o.z*3.1; h=position.y; l=o.x<0.?on.x:on.y; float r=mix(.43,.70,pow(h,.8));
        vec3 p=vec3(position.x*r,h*${R.toFixed(2)},position.z*r); p.x+=(-.34*h+.07*sin(h*5.-t*1.6+id))*h; p.z+=.06*sin(h*4.-t*1.3+id*2.)*h;
        vec4 v=viewMatrix*(o+vec4(p,0.)); vec3 n=normalize(mat3(viewMatrix)*vec3(position.x,.12,position.z)); e=abs(dot(n,normalize(-v.xyz)));
        w=vec2(uv.x*2.+id*.13,h*.62-t*.30+id*.21); gl_Position=projectionMatrix*v; }`,
    fragmentShader: `uniform sampler2D n; varying vec2 w; varying float h,e,l;
      void main(){ if(l<.01) discard; float k=texture2D(n,w).r*.75+texture2D(n,w*vec2(1.7,1.9)+.37).r*.45; float up=max(0.,1.-h), a=smoothstep(.02,.26,h)*up*sqrt(up)*pow(max(e,0.),1.7)*(.13+k*.42);
        gl_FragColor=vec4(mix(vec3(1.,.74,.54),vec3(1.,.93,.86),smoothstep(.05,.7,h)),min(a,.36)*l); }`
  });
  const q = new THREE.InstancedMesh(g, m, big); q.frustumCulled = false; q.renderOrder = 5; fans.slice(0, big).forEach(([x, , z], i) => q.setMatrixAt(i, M.makeTranslation(x, TOP + .30, z))); into('c').add(q);
}
{
  const A = [], B = [], P = [];
  for (const c of CH) for (let i = 0; i < 9; i++) for (const s of [-1, 1]) for (let j = 0; j < 3; j++) { const x = c.z - (fanX(i) + fanX(i + 1)) / 2, y = 2.40 + j * .36; A.push(c.x + s * (HW + 1.55), y - .16 + .05 * j, x); B.push(c.x + s * (HW - .30), y, x); P.push(i * .173 + j * .41 + (s > 0 ? 0 : .5), .15 - .025 * j, .085 - .02 * j); }
  const n = 14, pos = [], idx = []; for (let i = 0; i <= n; i++) pos.push(i / n, -1, 0, i / n, 1, 0); for (let i = 0; i < n; i++) idx.push(i * 2, i * 2 + 1, i * 2 + 2, i * 2 + 1, i * 2 + 3, i * 2 + 2);
  const g = new THREE.InstancedBufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setIndex(idx); const at = (k, a) => g.setAttribute(k, new THREE.InstancedBufferAttribute(new Float32Array(a), 3)); at('a', A); at('b', B); at('q', P); g.instanceCount = A.length / 3;
  const m = new THREE.ShaderMaterial({
    transparent: true, depthWrite: false, side: THREE.DoubleSide, uniforms: air,
    vertexShader: `attribute vec3 a,b,q; uniform float t; uniform vec2 on; varying float s,u,l; varying vec2 w;
      void main(){ u=position.x; s=position.y; l=a.x<0.?on.x:on.y; vec4 p=modelViewMatrix*vec4(mix(a,b,u),1.), p1=modelViewMatrix*vec4(b,1.), p0=modelViewMatrix*vec4(a,1.);
        vec2 d=normalize(p1.xy/-p1.z-p0.xy/-p0.z); p.xy+=vec2(-d.y,d.x)*s*mix(q.y,q.z,smoothstep(0.,.8,u)); w=vec2(s*.11+q.x,u*.9-t*.42+q.x); gl_Position=projectionMatrix*p; }`,
    fragmentShader: `uniform sampler2D n; varying float s,u,l; varying vec2 w; void main(){ float k=texture2D(n,w).r; float e=1.-s*s; gl_FragColor=vec4(.70,.88,1.,e*e*smoothstep(0.,.42,u)*(1.-smoothstep(.84,1.,u))*(.10+k*.85)*.85*l); }`
  });
  const q = new THREE.Mesh(g, m); q.frustumCulled = false; q.renderOrder = 5; into('c').add(q);
}

/* first floor: slab, see-through raised floor in 600 mm tiles, low walls, room names, then the units and pipes */
let addPins = () => {};
function openFloor() {
  if (levels[1]) return; const was = world, f = firstFloor(); world = new THREE.Group(); world.visible = false; scene.add(world); levels[1] = world; GROUPS.push(...f.groups);
  const PUFFS = [], DRIFTS = [], keep = bins; bins = {}; const A = (x, z) => [(x - 1200) * .025904, (z - 819) * .025904 + 27];
  for (const [x0, z0, x1, z1] of FLOOR) box('slab', x0, x1, -.2, 0, z0, z1, 0);
  /* walls cut at WALL above the raised floor and see-through, so the rooms show and the pipes stay in sight. Openings are the doors of the plan. */
  const WALL = 1.5, edge = (x0, z0, x1, z1) => { const w = .06; box('curb', Math.min(x0, x1) - w, Math.max(x0, x1) + w, -.2, FL, Math.min(z0, z1) - w, Math.max(z0, z1) + w, 0); };
  const wall = (x0, z0, x1, z1) => { const w = .05, a = Math.min(x0, x1) - w, b = Math.max(x0, x1) + w, c = Math.min(z0, z1) - w, d = Math.max(z0, z1) + w; box('curb', a, b, FL + .004, FL + .05, c, d, 0); box('glass', a, b, FL + .05, FL + WALL, c, d, 0); box('cap', a - .01, b + .01, FL + WALL, FL + WALL + .035, c - .01, d + .01, 0); };
  const door = (h, along, out, w) => inFrame([h[0], FL, h[1]], along, UP1, () => {      // see-through leaf standing open, with its swing on the floor. h = hinge, along = the closed leaf, out = the side it opens to
    const s = Math.sign(dot(cross(along, UP1), out)) || 1, t = 65 * Math.PI / 180, c = Math.cos(t), d = Math.sin(t) * s;
    inFrameIn([0, 0, 0], [c, 0, d], () => { box('leaf', 0, w - .02, .03, WALL, -.025, .025, 0); box('cap', 0, w - .02, WALL, WALL + .035, -.03, .03, 0); for (const z of [-.045, .045]) box('zinc', w - .16, w - .06, 1.0, 1.03, z - .012, z + .012, 0); });
    for (let i = 0; i < 14; i++) { const a = i / 14 * Math.PI / 2, b = (i + 1) / 14 * Math.PI / 2, P = (r, q) => [r * Math.cos(q), .014, r * Math.sin(q) * s]; quad('cap', P(w - .035, a), P(w, a), P(w, b), P(w - .035, b), UP1); }
  });
  const run = (out, x0, z0, x1, z1, doors = []) => {          // one wall with its door openings, given along the wall; doors open to the side out
    const up = Math.abs(z1 - z0) > Math.abs(x1 - x0), at = v => up ? [x0, v] : [v, z0], cuts = doors.map(d => [Math.min(...d), Math.max(...d)]).sort((a, b) => a[0] - b[0]); let v = Math.min(up ? z0 : x0, up ? z1 : x1); const end = Math.max(up ? z0 : x0, up ? z1 : x1);
    for (const [a, b] of cuts) { wall(...at(v), ...at(a)); for (const e of [a, b]) { const [x, z] = at(e); box('cap', x - .07, x + .07, FL, FL + WALL + .035, z - .07, z + .07, 0); } v = b; const d = up ? [0, 0, 1] : [1, 0, 0], two = b - a > 1.35, w = (b - a - .14) / (two ? 2 : 1), p = at(a + .07), q = at(b - .07); door(p, d, out, w); if (two) door(q, mul(d, -1), out, w); } wall(...at(v), ...at(end));
  };
  for (const q of [-1, 1]) {
    const [x0, z0, x1, z1] = FLOOR[q < 0 ? 0 : 1], ix = q < 0 ? x1 : x0, ox = q < 0 ? x0 : x1, X = x => -q * A(x, 0)[0], Z = z => A(0, z)[1];
    for (const w of [[x0, z0, x1, z0], [x0, z1, x1, z1], [ox, z0, ox, z1], [ix, z0, ix, FLOOR[2][1]], [ix, FLOOR[2][3], ix, z1]]) { edge(...w); wall(...w); }
    const v0 = q < 0 ? 815 : 878, v1 = q < 0 ? 906 : 960, vd = [v0 + 28, v1 - 12];      // the small lobby where the pipes leave for the other side
    for (const [a, b, c, d, ...doors] of [[232, 365, 749, 365], [749, 150, 749, 365, [269, 335]], [563, 365, 563, 452, [378, 413]], [526, 452, 526, 1185], [633, 452, 633, 1185, [582, 702], [936, 1070]], [526, 452, 633, 452], [526, 1185, 633, 1185], [563, 1185, 563, 1316, [1232, 1265]], [232, 1316, 736, 1316, [608, 673]],
      [736, 545, 736, 1485, [726, 770], vd, [1118, 1160], [1262, 1304]], [736, 545, 905, 545], [736, 711, 905, 711], [736, v0, 802, v0], [736, v1, 905, v1], [802, v0, 802, v1, vd], [736, 1103, 905, 1103], [736, 1243, 905, 1243]]) run(b === d ? [0, 0, -1] : [-q, 0, 0], X(a), Z(b), X(c), Z(d), doors.map(e => e.map(b === d ? X : Z)));
    /* data hall: two pods on each side of a closed cold aisle. Rack places and floor grilles follow the plan; rack height, the aisle roof and doors, and the way the hot air goes back are assumed */
    const cold = X(399), top = FL + 2.0, crahs = f.groups.filter(g => g.id.includes(q < 0 ? 'DH1-' : 'DH2-')).map(g => g.pin);
    const no = q < 0 ? 1 : 2, zA = Z(432.4), zB = Z(848.9) + 13 * .8, units = f.groups.filter(g => g.id.includes(`DH${no}-`));
    GROUPS.push({ id: `DATA-HALL-${no}`, name: `Data hall ${no}`, tag: '', short: `Data hall ${no}`, floor: 1, hall: 1, spots: units.map(g => ({ tag: g.id, p: g.spots[0].p })), pin: [cold, top + .1, (zA + zB) / 2], box: [[cold - 2.09, FL, zA], [cold + 2.09, top, zB]], see: [[cold - 2.6, FL, zB], [cold + 2.6, FL, zB], [cold - 2.6, 3.7, zA], [cold + 2.6, 3.7, zA], [cold - 2.6, 3.4, zB]], wide: q < 0 ? [98, 21] : [82, 21], tall: q < 0 ? [97, 34] : [83, 34] });
    const side = Math.sign(crahs[0][0] - cold), xu = crahs[0][0], half0 = .905 + 1.18, bump = (z, c, r) => { const d = Math.max(0, 1 - Math.abs(z - c) / r); return d * d * (3 - 2 * d); }, pods = [[zA, zA + 12 * .8], [zB - 13 * .8, zB]], unitAt = z => Math.min(1, crahs.reduce((t, c) => t + bump(z, c[2], 2.3), 0)), podAt = z => Math.max(...pods.map(([a, e]) => Math.min(1, Math.max(0, Math.min(z - a, e - z) / .8 + .5))));
    for (const c of crahs) for (const d of [-.6, .6]) PUFFS.push({ o: [c[0], FL + 1.94, c[2] + d], r: [.40, 1.05], h: 1.35, st: 1.25, lean: [-side * 1.5, d * .5], hot: 1, a: 1.25, dir: -1, fade: 1.2 });       // drawn down into the top of the units
    const wallX = X(246), z0h = Z(371), z1h = Z(1310); for (const [k, y] of [[0, .26], [1, .44]]) DRIFTS.push({ hot: 0, along: Math.abs(wallX - xu), across: z1h - z0h, fn: (s, v) => { const z = z0h + (z1h - z0h) * v; return [[xu - side * .25 + (wallX - xu + side * .25) * s, y, z], (.45 + .75 * unitAt(z) * Math.pow(1 - s, 1.5)) * (k ? .8 : 1)]; } });      // cold air spreads under the raised floor
    for (const [z0, n] of [[432.4, 12], [848.9, 13]]) {
      const a = Z(z0), pitch = .8, e = a + n * pitch, half = .905, m = Math.sign(cold) || 1; quad('grate', [cold - half, FL + .008, a], [cold + half, FL + .008, a], [cold + half, FL + .008, e], [cold - half, FL + .008, e], UP1);
      for (const w of [-1, 1]) for (let i = 0; i < n; i++) {
        const z = a + i * pitch, f0 = cold + w * half, b0 = cold + w * (half + 1.18), lo = Math.min(f0, b0), hi = Math.max(f0, b0); box('rack', lo, hi, FL + .03, top, z + .006, z + pitch - .006, .008);
        for (const [x, y] of [[b0, 1], [f0, -1]]) { const x0 = x, x1 = x + w * y * .012; box('rackDoor', Math.min(x0, x1), Math.max(x0, x1), FL + .09, top - .05, z + .04, z + pitch - .04, 0); }
        for (let k = 0; k < 5; k++) { const y = FL + .45 + k * .3, x = b0 + w * .013; box('led', Math.min(x, x + w * .004), Math.max(x, x + w * .004), y, y + .018, z + .12 + ((i * 7 + k * 3) % 5) * .1, z + .17 + ((i * 7 + k * 3) % 5) * .1, 0); }
      }
      for (let i = 0, k = Math.round((e - a) / 1.7), l = (e - a) / k; i < k; i++) { const z = a + (i + .5) * l;
        for (const w of [-1, 1]) { const f = w === side ? 0 : 1, v = Math.sin(i * 2.4 + z0 + w); PUFFS.push({ o: [cold + w * (half0 + .42), FL + .04, z + v * .25], r: [.42, f ? 1.45 : 1.05], h: (f ? 3.15 : 2.95) + v * .2, st: 1.75, lean: [side * (f ? 4.7 + v * .6 : 1.3), v * .5], hot: 1, a: f ? 1.6 : 1.2, fade: f ? 1.0 : 1.35, rack: -w }); }       // rises behind the racks and is blown to the cooling units
        for (const d of [-.36, .36]) PUFFS.push({ o: [cold + d, FL + .02, z + d * 1.1], r: [.45, .62], h: 2.05, st: 1.9, lean: [0, 0], hot: 0, a: 2, fade: .8 }); }       // comes up through the floor grilles and fills the cold aisle
      box('aisle', cold - half, cold + half, top - .02, top + .02, a, e, 0); for (let i = 0; i <= n; i += 1) box('cap', cold - half, cold + half, top + .02, top + .035, a + i * pitch - .015, a + i * pitch + .015, 0);          // roof of the cold aisle
      for (const z of [a - .04, e + .04]) { for (const w of [-1, 1]) box('aisle', Math.min(cold, cold + w * half) + .01, Math.max(cold, cold + w * half) - .01, FL + .03, top, z - .02, z + .02, 0); for (const x of [cold - half, cold, cold + half]) box('cap', x - .025, x + .025, FL, top + .035, z - .03, z + .03, 0); box('cap', cold - half, cold + half, top, top + .05, z - .03, z + .03, 0); }      // its sliding doors
      const sign = tex(1024, 160, g => { g.fillStyle = '#0f3f73'; g.fillRect(0, 0, 1024, 160); g.fillStyle = '#eaf6ff'; g.font = '700 104px "IBM Plex Sans",Arial,sans-serif'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText('COLD AISLE', 512, 86); });
      for (const [z, r] of [[e + .10, 0], [a - .10, Math.PI]]) { const m = new THREE.Mesh(new THREE.PlaneGeometry(1.86, .29), new THREE.MeshBasicMaterial({ map: sign, toneMapped: false })); m.position.set(cold, top + .19, z); m.rotation.y = r; world.add(m); }
    }
    for (let i = 0; i < TPRACK.n; i++) {                        // nine racks in the third party room
      const x = q * (TPRACK.x0 + (i + .5) * TPRACK.w), w = TPRACK.w / 2 - .008, z0 = TPRACK.z - TPRACK.d / 2, z1 = TPRACK.z + TPRACK.d / 2; box('rack', x - w, x + w, FL + .03, top, z0, z1, .008);
      for (const [z, e] of [[z0, -.012], [z1, .012]]) box('rackDoor', x - w + .03, x + w - .03, FL + .09, top - .05, Math.min(z, z + e), Math.max(z, z + e), 0); for (let k = 0; k < 5; k++) box('led', x - .2 + ((i * 7 + k * 3) % 5) * .08, x - .16 + ((i * 7 + k * 3) % 5) * .08, FL + .45 + k * .3, FL + .468 + k * .3, z1 + .012, z1 + .016, 0);
    }
    for (const [a, b, c, d] of COLUMNS[q < 0 ? 0 : 1]) { const e = q < 0 ? X(a) : (a - 126) * .025904, f = q < 0 ? X(c) : (c - 126) * .025904, g = q < 0 ? 0 : 10; box('column', Math.min(e, f), Math.max(e, f), -.02, FL + WALL + .02, Z(b + g), Z(d + g), .01); }
    for (const [t, x, z, w] of [[`LV / UPS ROOM ${q < 0 ? 'A' : 'B'}`, 400, 235, 5.4], [`DATA HALL ${q < 0 ? 1 : 2}`, 385, 830, 4.6], [`3RD PARTY ROOM ${q < 0 ? 1 : 2}`, 470, 1374, 5.6]]) {
      const [px, pz] = A(x, z), m = new THREE.Mesh(new THREE.PlaneGeometry(w, w / 8), new THREE.MeshBasicMaterial({ map: tex(1024, 128, g => { g.fillStyle = '#eaf1f6'; g.font = '700 92px "IBM Plex Sans",Arial,sans-serif'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText(t, 512, 68); }), transparent: true, opacity: .8, depthWrite: false, toneMapped: false })); m.rotation.x = -Math.PI / 2; m.position.set(-q * px, FL + .01, pz); m.renderOrder = 3; world.add(m);
    }
  }
  for (const z of [FLOOR[2][1], FLOOR[2][3]]) { edge(FLOOR[2][0], z, FLOOR[2][2], z); wall(FLOOR[2][0], z, FLOOR[2][2], z); }
  const tileT = tex(256, 256, (g, w) => { g.clearRect(0, 0, w, w); g.fillStyle = 'rgba(206,222,234,.13)'; g.fillRect(0, 0, w, w); g.strokeStyle = 'rgba(232,241,247,.55)'; g.lineWidth = 5; g.strokeRect(0, 0, w, w); }); tileT.repeat.set(1 / .6, 1 / .6);
  mats.sheet = new THREE.MeshBasicMaterial({ map: tileT, transparent: true, depthWrite: false, toneMapped: false }); for (const [x0, z0, x1, z1] of FLOOR) quad('sheet', [x0, FL, z0], [x1, FL, z0], [x1, FL, z1], [x0, FL, z1], UP1);
  if (options.power) inLayer('p~', boards);
  for (const b of [bins, f.bins]) for (const k in b) show(k, geo(b[k])); breeze(PUFFS, DRIFTS); hang(); bins = keep; world = was; addPins(1); stream();
}

/* ---------- power, fuel and the other levels ----------
   Places are read from the approved power layout, SD-ELEC-009 Rev 01 (first floor, ground, basement). Shapes are simple. */
const thing = (floor, id, name, short, b, o = {}) => { const [x0, x1, y0, y1, z0, z1] = b, m = [(x0 + x1) / 2, (y0 + y1) / 2, (z0 + z1) / 2]; const g = { id, name, tag: o.tag === undefined ? id : o.tag, short, floor, mode: 'p', minor: o.minor, words: o.words || '', spots: (o.spots || [id]).map((t, i) => Array.isArray(t) ? { tag: t[0], p: t[1] } : { tag: t, p: [m[0], y1, m[2]] }), pin: [m[0], y1 + .08, m[2]], box: [[x0, y0, z0], [x1, y1, z1]], hall: o.hall ? 2 : 0, see: [x0, x1].flatMap(x => [y0, y1 + (o.up || 0)].flatMap(y => [z0, z1].map(z => [x, y, z]))).concat(o.see || []), wide: [o.az || 58, o.el || 30], tall: [o.az || 58, o.el || 36] }; GROUPS.push(g); return g; };
const cabinets = (x0, x1, y, h, z0, z1, n, face, m = 'board') => {      // a row of n cubicles with doors on one side. face: 1 or -1 along z, 2 or -2 along x
  box('dark', x0 + .02, x1 - .02, y, y + .1, z0 + .02, z1 - .02, 0); box(m, x0, x1, y + .1, y + h, z0, z1, .012); const long = Math.abs(face) === 1, L = long ? x1 - x0 : z1 - z0, w = L / n;
  for (let i = 0; i < n; i++) { const a = (long ? x0 : z0) + i * w + .02, b = a + w - .04, q = (u0, u1, v0, v1, t, k) => { if (long) { const z = face > 0 ? z1 : z0; box(k, u0, u1, v0, v1, Math.min(z, z + face * t), Math.max(z, z + face * t), .003); } else { const x = face > 0 ? x1 : x0, f = Math.sign(face); box(k, Math.min(x, x + f * t), Math.max(x, x + f * t), v0, v1, u0, u1, .003); } };
    q(a, b, y + .14, y + h - .06, .018, m === 'board' ? 'boardDoor' : 'crahDoor'); q(a + w * .32, b - w * .32, y + h * .66, y + h * .76, .026, 'screen'); q(b - .07, b - .04, y + h * .42, y + h * .54, .04, 'zinc'); q(a + .05, a + .08, y + h * .84, y + h * .87, .028, 'led'); }
};
const panelBox = (x, y, z, face) => { const w = .35, d = .1; if (Math.abs(face) === 1) { box('board', x - w, x + w, y, y + 1.1, z - d, z + d, .01); box('boardDoor', x - w + .03, x + w - .03, y + .04, y + 1.06, face > 0 ? z + d : z - d - .015, face > 0 ? z + d + .015 : z - d, .003); } else { box('board', x - d, x + d, y, y + 1.1, z - w, z + w, .01); box('boardDoor', face > 0 ? x + d : x - d - .015, face > 0 ? x + d + .015 : x - d, y + .04, y + 1.06, z - w + .03, z + w - .03, .003); } };
if (options.power) [-1, 1].forEach((q, i) => {
  const s = 'AB'[i], f = i ? b : a, c = CH[i], of = id => GROUPS.find(g => g.id === id), side = az => i ? 180 - az : az, od = i ? 14.95 : -14.9, V3 = (i ? [396, 299, 202] : [737, 834, 931]).map(x => f(x, 71)), U = f(i ? 427 : 714, 312), P = PUMPS.slice(i * 2, i * 2 + 2).map(p => p[0]), z = i ? 11.39 : 11.31, z1 = c.z - LEN, B = i ? [23.11, 19.16] : [-23.27, -18.7];
  thing(0, 'DB-WC-ODU-' + s, 'Panel', 'ODU-' + s, [od - .5, od + .5, .8, 2.2, 10.95, 11.25], { minor: 1, az: side(-58), el: 34, see: V3.flatMap(p => [[p[0] - .6, 0, p[2]], [p[0] + .6, 1.8, p[2]]]), words: 'It feeds the outdoor units of the VRF.' });
  of('CH-WC-0' + (i + 1)).pw = { wide: [side(-60), 24], tall: [side(-66), 30], see: [...B.flatMap(x => [[x - .6, 0, z], [x + .6, 2.6, z]]), [c.x - 1.2, 3.6, z1], [c.x + 1.2, 3.6, z1], [c.x + 1.2, 3.6, z1 + 3], [c.x - 1.2, 3.6, z1 + 3]], spots: [{ tag: 'CH-WC-0' + (i + 1), p: [c.x, 3.2, z1 + .1] }], words: 'Two supplies, each with its own breaker on the roof. The bright one is in use, the dark one waits.' };
  of('CHWP-WC-0' + (i + 1)).pw = { wide: [side(125), 34], tall: [side(125), 40], see: P.flatMap(p => [[p[0] - .5, 0, p[2]], [p[0] + q * 1.1, 2.6, p[2]]]), words: 'One pump runs, one waits. Each has its supply from another side.' };
  of('PU-WC-0' + (i + 1)).pw = { see: [[U[0] - 1, .3, U[2] - 1], [U[0] + 1, 2.6, U[2] + .4]], words: 'One supply.' };
});
function boards() {
  const y = FL + .02, B = (t, short, x0, x1, z0, z1, h, n, face, m, w) => { cabinets(x0, x1, y, h, z0, z1, n, face, m); thing(1, t, w, short, [x0, x1, y, y + h, z0, z1], { az: face > 0 ? 70 : -70, el: face > 0 ? 30 : 50, up: 1.1, spots: [[t, [(x0 + x1) / 2, y + h * .7, face > 0 ? z1 : z0]]] }); };
  const T = { 'MDB-WC-': ['Main board', 10, 1, 'board'], 'USMDB-WC-IT-': ['UPS board for the racks', 6, 1, 'board'], 'USMDB-WC-ME-': ['UPS board for the cooling', 4, -1, 'board'], 'UPS-WC-ME-': ['UPS for the cooling', 1, 1, 'upsm'], 'UPS-WC-IT-': ['UPS for the racks', 3, 1, 'upsm'] };
  for (const t in BOARDS) { const [x0, x1, z0, z1, h] = BOARDS[t], [w, n, f, m] = T[t.slice(0, -1)]; B(t, t.replace('-WC', ''), x0, x1, z0, z1, h, n, f, m, `${w} ${t.slice(-1)}`); }
  for (const t in PANELS) { const [x, z, f] = PANELS[t]; panelBox(x, FL + .7, z, f); thing(1, t, 'Panel', t.replace('DB-WC-', '').replace('&', '&amp;'), [x - .4, x + .4, FL + .6, FL + 1.9, z - .4, z + .4], { az: { 1: 70, '-1': -70, 2: 20, '-2': 160 }[f], up: .9 }); }
  for (const q of [-1, 1]) { const n = q < 0 ? 1 : 2, x = [q * TPRACK.x0, q * (TPRACK.x0 + TPRACK.n * TPRACK.w)].sort((a, b) => a - b), z0 = TPRACK.z - TPRACK.d / 2, z1 = TPRACK.z + TPRACK.d / 2, y1 = FL + 2;
    thing(1, `TPR-${n}`, `3rd party room ${n}`, `Racks TPR ${n}`, [...x, FL, y1, z0, z1], { tag: '9 racks', az: q < 0 ? 62 : 118, el: 34, up: .7, spots: [[`GUI-TPR${n}-${'AB'[n - 1]}`, [q * 20.4, FL + 2.52, z0 - .03]], [`GUI-TPR${n}-${'BA'[n - 1]}`, [q * 18.2, FL + 2.52, z1 + .03]]], words: 'Every rack takes power from two busways, one on each side.' });
    const g = GROUPS.find(k => k.id === `DATA-HALL-${n}`), r = v => q * (v + (q < 0 ? .18 : -.18)), o = v => q * (v - (q < 0 ? .18 : -.18)); g.pw = { words: '50 racks. Every rack takes power from two busbars, one from each side.', spots: [[`BD-WC-DH${n}-A`, [r(ROWAT[1]), FL + 2.7, 31]], [`BD-WC-DH${n}-B`, [o(ROWAT[1]), FL + 2.7, 33.4]]].map(([tag, p]) => ({ tag, p })) }; }
}
/* one more level: floor, low walls you can see through, room names, and what stands in the rooms */
function sheetOf(lv, draw) {
  const was = world, keep = bins; bins = {}; world = new THREE.Group(); world.visible = false; scene.add(world); levels[lv] = world;
  const H = 1.5, wall = (x0, z0, x1, z1) => { const w = .08, a = Math.min(x0, x1) - w, b = Math.max(x0, x1) + w, c = Math.min(z0, z1) - w, d = Math.max(z0, z1) + w; box('curb', a, b, 0, .08, c, d, 0); box('glass', a, b, .08, H, c, d, 0); box('cap', a - .01, b + .01, H, H + .04, c - .01, d + .01, 0); }, room = (x0, z0, x1, z1) => { wall(x0, z0, x1, z0); wall(x0, z1, x1, z1); wall(x0, z0, x0, z1); wall(x1, z0, x1, z1); };
  const say = (t, x, z, w, y = .012) => { const m = new THREE.Mesh(new THREE.PlaneGeometry(w, w / 8), new THREE.MeshBasicMaterial({ map: tex(1024, 128, g => { g.fillStyle = '#eaf1f6'; g.font = '700 84px "IBM Plex Sans",Arial,sans-serif'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText(t, 512, 68); }), transparent: true, opacity: .82, depthWrite: false, toneMapped: false })); m.rotation.x = -Math.PI / 2; m.position.set(x, y, z); m.renderOrder = 3; world.add(m); };
  draw({ wall, room, say }); for (const k in bins) show(k, geo(bins[k])); hang(); bins = keep; world = was; addPins(lv);
}
const posts = (skip) => { for (const x of [-25, -16.9, -8.6, 0, 8.6, 16.9, 25]) for (const z of [10.96, 17.7, 23.4, 31.7, 37.5, 44.4]) if (!skip(x, z)) box('column', x - .3, x + .3, 0, 1.54, z - .3, z + .3, .01); };
const oil = (...p) => pipe('fuel', p, .045, { seg: 10 });
function groundFloor({ wall, room, say }) {
  box('slab', -25.2, 25.2, -.2, 0, 10.6, 47.8, 0); wall(-25.1, 10.7, 25.1, 10.7); wall(-25.1, 44.6, 25.1, 44.6); wall(-25.1, 10.7, -25.1, 44.6); wall(25.1, 10.7, 25.1, 44.6); wall(-8.2, 10.7, -8.2, 27.4); wall(-25.1, 27.4, -8.2, 27.4); say('GENERATOR ROOM', -21.3, 20.9, 5.6); say('LOBBY AND OTHER ROOMS', 6, 30, 11); posts((x, z) => x > -24 && x < -9 && z < 26); room(-7.6, 17.6, 7.6, 23.6); say('STAIRS AND LIFTS', 0, 20.6, 7);
  const gen = (s, z) => { const x0 = -19.9, x1 = -13.7, m = z + 1.17; box('dark', x0 + .4, x1, .05, .35, m - .55, m + .55, .02); box('dark', x0, x0 + .75, .3, 2.25, z, z + 2.34, .03); box('coil', x0 - .02, x0, .5, 2.05, z + .2, z + 2.14, 0); box('engine', x0 + 1, x0 + 3.7, .45, 1.45, m - .5, m + .5, .05); for (let i = 0; i < 6; i++) for (const q of [-.36, .36]) box('engine', x0 + 1.1 + i * .42, x0 + 1.42 + i * .42, 1.45, 1.75, m + q - .2, m + q + .2, .03);
    cyl('zinc', [x0 + 2.3, 1.75, m], [x0 + 2.3, 3.1, m], .16, 18); cyl('zinc', [x0 + 2.3, 3.0, m], [x0 - 4.6, 3.0, m], .16, 18); cyl('genend', [x0 + 3.75, 1.0, m], [x0 + 5.2, 1.0, m], .55, 26); box('board', x0 + 5.25, x1, .35, 1.75, m - .5, m + .5, .02); box('screen', x1, x1 + .02, 1.2, 1.5, m - .25, m + .25, 0); thing(2, 'GEN-WC-' + s, 'Generator', 'Generator ' + s, [x0, x1, 0, 2.25, z, z + 2.34], { spots: [['GEN-WC-' + s, [x1, 1.5, m]]] }); };
  gen('A', 14.07); gen('B', 22.7);
  const day = (s, x0, x1, z0, z1, gz) => { const a = (x0 + x1) / 2, c = (z0 + z1) / 2; box('conc', x0, x1, 0, .12, z0, z1, .01); for (const x of [a - .45, a + .45]) for (const z of [c - .45, c + .45]) box('steel', x - .04, x + .04, .12, .5, z - .04, z + .04, 0); box('fueltank', a - .5, a + .5, .5, 1.6, c - .5, c + .5, .02); cyl('zinc', [a, 1.6, c], [a, 2.4, c], .03, 10); oil([a + .3, 1.6, c], [a + .3, 2.05, c], [a + .3, 2.05, gz], [a + .3, 1.2, gz]); thing(2, 'FUT-WC-02' + s, 'Day tank', 'Day tank ' + s, [x0, x1, 0, 1.7, z0, z1], { spots: [['FUT-WC-02' + s, [a, 1.6, c]]] }); };
  day('A', -18.4, -16.7, 17.5, 19.2, 15.7); day('B', -18.6, -16.8, 25.3, 27.0, 24.4);
  const G = (t, short, x0, x1, z0, z1) => { cabinets(x0, x1, 0, 2.2, z0, z1, 4, -2); thing(2, t, 'Generator board', short, [x0, x1, 0, 2.2, z0, z1], { az: 155, spots: [[t, [x0, 1.6, (z0 + z1) / 2]]] }); }; G('GMDB-WC-A', 'GMDB-A', -9.6, -8.35, 14.3, 17.7); G('GMDB-WC-B', 'GMDB-B', -9.6, -8.35, 20.7, 24.0);
  panelBox(-14.3, .8, 10.95, 1); thing(2, 'DB-WC-AUX-B', 'Panel', 'AUX-B', [-14.7, -13.9, .7, 2, 10.8, 11.2]); panelBox(-8.45, .8, 18.9, -2); thing(2, 'DB-WC-AUX-A', 'Panel', 'AUX-A', [-8.7, -8.3, .7, 2, 18.5, 19.3]);
}
function basement({ wall, room, say }) {
  box('slab', -25.2, 25.2, -.2, 0, 4.6, 48.6, 0); wall(-25.1, 4.7, 25.1, 4.7); wall(-25.1, 48.5, 25.1, 48.5); wall(-25.1, 4.7, -25.1, 48.5); wall(25.1, 4.7, 25.1, 48.5); say('CAR PARK', 0, 34.5, 7); posts((x, z) => (z > 17 && z < 24 && Math.abs(x) > 10 && Math.abs(x) < 18) || z > 44 && x < 7); room(-7.6, 17.6, 7.6, 23.6); say('STAIRS AND LIFTS', 0, 20.6, 7); for (const [z0, z1] of [[25.5, 30.5], [38, 43]]) for (let x = -23.5; x < 24; x += 2.6) box('massline', x - .04, x + .04, 0, .012, z0, z1, 0);
  room(-25.1, 4.7, -19.9, 10.9); say('FUEL PUMP ROOM', -22.5, 12.0, 4.8);
  const pumps = [['FU-SP-01A', 6.4], ['FU-SP-02A', 7.2], ['FU-SP-01B', 8.3], ['FU-SP-02B', 9.1]]; for (const [t, z] of pumps) { box('conc', -23.2, -21.6, 0, .2, z - .25, z + .25, .01); cyl('dark', [-22.3, .5, z], [-21.7, .5, z], .16, 18); cyl('redbox', [-22.9, .5, z], [-22.35, .5, z], .13, 18); oil([-22.75, .55, z], [-22.75, 1.25, z], [-24.6, 1.25, z]); oil([-22.55, .55, z], [-22.55, 1.0, z], [-20.7, 1.0, z]); thing(3, t, 'Fuel pump', t.replace('FU-SP-', 'Pump '), [-23.2, -21.6, 0, .75, z - .3, z + .3], { spots: [[t, [-22.0, .68, z]]] }); }
  for (const [z0, z1] of [[6.4, 7.2], [8.3, 9.1]]) { oil([-24.6, 1.25, z0], [-24.6, 1.25, z1]); oil([-20.7, 1.0, z0], [-20.7, 1.0, z1]); }
  for (const [s, z] of [['A', 9.65], ['B', 10.4]]) { panelBox(-20.05, .8, z, -2); thing(3, `FPCP-WC-${s}-01`, 'Fuel control panel', 'Fuel panel ' + s, [-20.4, -19.9, .7, 2, z - .35, z + .35]); }
  const bat = (s, x0, x1) => { room(x0, 17.4, x1, 23.1); say('BATTERY ROOM ' + s, (x0 + x1) / 2, 24.1, 4.6); const rack = (x, z0, n) => { for (let i = 0; i < n; i++) cabinets(x - .3, x + .3, 0, 1.9, z0 + i * .66, z0 + i * .66 + .62, 1, x < (x0 + x1) / 2 ? 2 : -2, 'battery'); }; rack(x0 + .5, 19.3, 2); rack(x0 + .5, 20.9, 3); rack(x1 - .5, 19.6, 5); thing(3, 'GAS-BAT-' + s, 'Battery Room ' + s, 'Batteries ' + s, [x0, x1, 0, 1.9, 17.4, 23.1], { tag: '', hall: 1, words: 'Eight battery cabinets for the racks and two for the cooling: about 10 minutes at full load. The room has its own gas system.', spots: [['UPS-WC-IT-' + s, [x1 - .5, 1.9, 21.2]], ['UPS-WC-ME-' + s, [x0 + .5, 1.9, 19.95]], ['GAS-BAT-' + s, [(x0 + x1) / 2, 1.2, 17.6]]] }); }; bat('A', -15.5, -11.1); bat('B', 12.6, 17.0);
  for (const [a, b] of [[-24.6, -17.9], [-17.9, -7.05], [-7.05, -2.7], [-2.7, 1.55], [1.55, 6.9]]) room(a, 44.2, b, 48.5); say('MV SWITCHGEAR', -12.5, 43.4, 5); say('TRANSFORMERS', -.2, 43.4, 5); cabinets(-15.6, -9.4, 0, 2.1, 46.2, 47.6, 8, -1);
  for (const [s, x] of [['A', -4.7], ['B', -.45], ['', 4.6]]) { box('conc', x - .85, x + .85, 0, .1, 45.3, 47.5, .01); for (const z of [45.75, 46.4, 47.05]) { cyl('trafo', [x, .35, z], [x, 1.65, z], .29, 22); box('dark', x - .16, x + .16, .1, 1.95, z - .1, z + .1, .01); } box('dark', x - .16, x + .16, .15, .4, 45.45, 47.35, .01); box('dark', x - .16, x + .16, 1.7, 1.95, 45.45, 47.35, .01); if (s) thing(3, 'TX-WC-' + s, 'Transformer', 'Transformer ' + s, [x - .85, x + .85, 0, 2, 45.3, 47.5], { spots: [['TX-WC-' + s, [x, 1.95, 46.4]]] }); }
}
function outside({ say }) {
  const px0 = 32.9, px1 = 40.2, pz0 = 22.4, pz1 = 29.1; for (const [a, b, c, d, m] of [[-34, px0, 0, 56, 'pave'], [px1, 46, 0, 56, 'ground'], [px0, px1, 0, pz0, 'ground'], [px0, px1, pz1, 56, 'ground']]) box(m, a, b, -.25, 0, c, d, 0);
  box('pit', px0, px1, -3.1, -2.9, pz0, pz1, 0); box('pit', px0 - .15, px0, -2.9, 0, pz0, pz1, 0); box('pit', px1, px1 + .15, -2.9, 0, pz0, pz1, 0); box('pit', px0, px1, -2.9, 0, pz0 - .15, pz0, 0); box('pit', px0, px1, -2.9, 0, pz1, pz1 + .15, 0); box('pit', px0, px1, -2.9, -.6, 25.65, 25.85, 0);
  /* the building as a see-through block, floor by floor */
  const L = [[-25.2, 25.2, 10.6, 44.6, 0, 4.3], [-25.2, 25.2, 9.55, 44.45, 4.5, 8.8]]; for (const [a, b, c, d, y0, y1] of L) { box('mass', a, b, y0, y1, c, d, 0); for (const y of [y0, y1]) for (const q of [[a, b, c - .05, c + .05], [a, b, d - .05, d + .05], [a - .05, a + .05, c, d], [b - .05, b + .05, c, d]]) box('massline', q[0], q[1], y, y + .1, q[2], q[3], 0); }
  for (const x of [-20.75, 20.8]) { box('panel', x - 1.17, x + 1.17, 9.8, 11.4, 12.8, 26, .02); cyl('white', [x, 10.9, 33.4], [x, 10.9, 41.1], 1.05, 26); } box('mass', -16.5, 16.5, 8.9, 12.2, 17.3, 27.5, 0);
  for (const [s, z] of [['A', 24.1], ['B', 27.4]]) { const y = -1.75; cyl('fueltank', [34.9, y, z], [38.3, y, z], .775, 34); for (const x of [35.8, 37.4]) { cyl('zinc', [x, y + .74, z], [x, y + 1.0, z], .4, 24); cyl('dark', [x, y + 1.0, z], [x, y + 1.05, z], .43, 24); } for (const x of [35.3, 37.9]) box('conc', x - .15, x + .15, -2.9, y - .55, z - .7, z + .7, .02);
    cyl('zinc', [38.1, y + .7, z], [38.1, 2.4, z], .03, 10); cyl('zinc', [38.1, 2.4, z], [38.1, 2.55, z], .09, 12); const q = s === 'A' ? 0 : .5; oil([37.4, y + 1.05, z], [37.4, -.35, z], [33.4 + q, -.35, z], [33.4 + q, .12, z], [33.4 + q, .12, 3.2 + q], [-22 + q, .12, 3.2 + q], [-22 + q, .12, 9.4]);
    thing(4, 'FUT-WC-01' + s, 'Underground fuel tank', 'Fuel tank ' + s, [34.9, 38.3, -2.6, -.7, z - .8, z + .8], { spots: [['FUT-WC-01' + s, [36.6, y + .8, z]]], el: 58, words: '6 m³ under the ground. The generator of this side runs at least 12 hours on it.' }); }
  box('board', 41.4, 42.2, 0, 1.2, 25, 26.6, .02); say('FUEL TANKS', 36.5, 30.6, 6); say('FUEL LINES TO THE PUMP ROOM', 6, 1.6, 12);
}
const LEVELS = [['', '', ''], ['first-floor', 'First floor', 'Blue air is cold: it runs under the floor to the cold aisles. Orange air is hot: it goes back to the cooling units.'], ['ground-floor', 'Ground floor', 'Two generators, each with its own day tank and its own board.'], ['basement', 'Basement', 'Transformers, batteries and the fuel pumps.'], ['outside', 'Outside', 'Two fuel tanks under the ground, one for each generator. The building is shown see-through.']];
const openLevel = lv => { if (lv === 1) openFloor(); else if (lv > 1 && !levels[lv]) sheetOf(lv, [0, 0, groundFloor, basement, outside][lv]); wire(lv); };
/* Cables and busbars of one level, drawn when the Power picture is first shown there. One mesh each, so each one can show its own state. */
const WIRES = [], wireDone = new Set(), breaker = new Map((options.cables || []).map(c => [c[0] + '>' + c[1], c[4] || '']));
const duct = (m, p, r, v) => { for (let i = 1; i < p.length; i++) {      // busbar trunking: a square box round its centre line
  const d = add(p[i], p[i - 1], -1), L = Math.hypot(...d), u = unit(d), [A, B] = basis(u), h = r * .72, a = add(p[i - 1], u, i > 1 ? -h : 0), e = add(p[i], u, i < p.length - 1 ? h : 0), c = [[h, h], [-h, h], [-h, -h], [h, -h]].map(([x, y]) => add(mul(A, x), B, y));
  c.forEach((q, k) => { const w = c[(k + 1) % 4]; quad(m, add(a, q), add(a, w), add(e, w), add(e, q), unit(add(q, w)), [[0, v], [1, v], [1, v + L], [0, v + L]]); }); for (const [P, k] of [[a, -1], [e, 1]]) quad(m, ...c.map(q => add(P, q)), mul(u, k), [[0, v], [0, v], [0, v], [0, v]]); v += L; } };
function wire(lv) {
  if (mode !== 'p' || lv > 3 || !levels[lv] || wireDone.has(lv)) return; wireDone.add(lv); const boxOf = t => GROUPS.find(g => g.id === t).box, was = world, keep = bins; world = levels[lv];
  cableWays(options.cables, boxOf, lv).forEach((w, n) => {
    bins = {}; let v = n * .77; for (const p of w.parts) { if (w.bar) duct('w', p, w.r, v); else { const l = Math.min(...p.slice(1).map((q, i) => Math.hypot(...add(q, p[i], -1)))); pipe('w', route(p, Math.min(.11, l * .48), 2), w.r, { seg: 6, v0: v }); } }
    for (const [p, d] of w.ends) if (d) turn('w', [p[0], p[1] - d * .02, p[2]], [0, d, 0], [[0, 0], [0, .17], [.38, .001]], 12); for (const p of w.drops) { pipe('w', p, .014, { seg: 4, v0: v }); const q = p[0]; box('w', q[0] - .05, q[0] + .05, q[1] - .02, q[1] + .06, q[2] - .07, q[2] + .07, 0); }      // the tap-off box of a rack and its lead
    const k = w.parts[0], a = k[k.length - 2], e = k[k.length - 1], mesh = new THREE.Mesh(geo(bins.w), mats['on' + 'AB'[+(w.side > 0)]]); mesh.matrixAutoUpdate = false; into('p').add(mesh); WIRES.push({ ...w, mesh, dot: w.dot || mul(add(a, e), .5), q: breaker.get(w.from + '>' + w.to) || (/^MDB/.test(w.from) && /^MDB/.test(w.to) ? 'Q8' : '') });
  }); bins = keep; world = was;
}
function current() { for (const w of WIRES) { const st = now && now.wire ? now.wire(w.from, w.to) : 'on'; w.mesh.material = st === 'dead' ? mats.dead : mats[st + 'AB'[+(w.side > 0)]]; } }      // which cables carry power now
function pickWires() { const own = focus ? new Set(ownSpots(focus).map(k => k.tag)) : null; for (const w of WIRES) w.mesh.visible = !own || own.has(w.from) || own.has(w.to); }      // close to a machine only its own cables are shown
const ownTag = t => !/-(RF|1F)-\d-/.test(t), ownSpots = g => (mode === 'p' && g.pw && g.pw.spots || g.spots).filter(k => ownTag(k.tag));
/* the labels of a close-up. Power: the machine itself, and each supply with its breaker number */
const spotsOf = g => mode === 'c' ? g.spots : (own => [...own, ...WIRES.filter(w => w.floor === level && !/^Batt/.test(w.from) && own.some(k => k.tag === w.to)).map(w => ({ tag: w.from, p: w.dot, feed: w.q })), ...WIRES.filter(w => w.floor === level && /^MDB/.test(w.to) && own.some(k => k.tag === w.from)).map(w => ({ tag: w.to, p: mul(add(w.parts[0][0], w.parts[0][1]), .5), feed: w.q }))])(ownSpots(g));
/* air in the data halls: the same smoke as over the chillers, wide and thin, no lines.
   puffs = soft columns [o base, r radius below and above, h height, st stretch along the row, lean sideways at the top, hot, a strength, dir 1 up or -1 drawn down]
   drifts = wide veils [fn(s, v) -> [point, strength], along and across in metres, hot]. s runs with the air, v from one side to the other. */
function breeze(puffs, drifts) {
  const uniforms = flowAir, look = `vec3 tone(float h,float k){ return h>.5?mix(vec3(1.,.44,.21),vec3(1.,.87,.77),k):mix(vec3(.27,.68,1.),vec3(.78,.93,1.),k); }
    float wisp(sampler2D n,vec2 w){ return texture2D(n,w*vec2(.13,.21)+.61).r*.72+texture2D(n,w*vec2(.27,.40)+.13).r*.48; }`;
  {
    const c = new THREE.CylinderGeometry(1, 1, 1, phone ? 14 : 20, phone ? 9 : 12, true); c.translate(0, .5, 0); const g = new THREE.InstancedBufferGeometry(); g.setIndex(c.index); for (const k of ['position', 'uv']) g.setAttribute(k, c.attributes[k]);
    const put = (k, n, f) => g.setAttribute(k, new THREE.InstancedBufferAttribute(new Float32Array(puffs.flatMap(f)), n)); put('o', 3, q => q.o); put('sz', 4, q => [...q.r, q.h, q.st]); put('ln', 4, q => [...q.lean, q.a, q.dir || 1]); put('kind', 4, q => [q.hot, q.fade || 1.5, Math.hypot(q.h, ...q.lean), q.rack || 0]); g.instanceCount = puffs.length;
    // the column is swept along its path, so it keeps soft sides from every angle. kind.w: on which side the racks stand; the smoke is thinned out just above them, so it never shows a cut edge.
    const m = new THREE.Mesh(g, new THREE.ShaderMaterial({ transparent: true, depthWrite: false, side: THREE.FrontSide, uniforms,
      vertexShader: `attribute vec3 o; attribute vec4 sz,ln,kind; uniform float t; varying vec2 w; varying float h,e,q,a,f,pale;
        void main(){ float id=o.x*1.7+o.z*3.1, b=step(.5,abs(kind.w)); h=position.y; q=kind.x; f=kind.y; float r=mix(sz.x,sz.y,pow(h,.8));
          float y=mix(h,1.-(1.-h)*(1.-h),b), g=mix(h*h,h*h*h,b); vec3 C=vec3(ln.x*g,sz.z*y,ln.y*g), T=normalize(vec3(ln.x*mix(2.*h,3.*h*h,b),sz.z*mix(1.,2.*(1.-h)+.02,b),ln.y*mix(2.*h,3.*h*h,b)));
          vec3 S=abs(ln.x)+abs(ln.y)>.01?normalize(vec3(-ln.y,0.,ln.x)):vec3(0.,0.,1.), U=cross(S,T), N=normalize(U*position.x+S*position.z/sz.w), p=C+U*position.x*r+S*position.z*r*sz.w;
          p+=S*.13*sin(h*4.-t*1.1+id*2.)*h+U*.09*sin(h*5.-t*1.4+id)*h; vec4 v=viewMatrix*vec4(o+p,1.); e=abs(dot(normalize(mat3(viewMatrix)*N),normalize(-v.xyz)));
          float up=o.y+p.y-${FL.toFixed(3)}; float over=b*smoothstep(.15,.75,p.x*kind.w); pale=max(max(over*.78,b*.70*smoothstep(.30,1.15,-p.x*kind.w)),step(ln.w,0.)*.66); a=ln.z*(1.-.28*pale)*mix(1.,smoothstep(1.98,2.62,up),b*smoothstep(.22,.46,p.x*kind.w))*mix(1.,.34+.66*smoothstep(1.1,2.3,up),b); w=vec2(uv.x*(1.+sz.w)+id*.13,h*.29*kind.z-t*.27*ln.w+id*.21); gl_Position=projectionMatrix*v; }`,
      fragmentShader: `uniform sampler2D n; uniform float k; varying vec2 w; varying float h,e,q,a,f,pale; ${look}
        void main(){ float b=smoothstep(0.,.2,h)*pow(max(0.,1.-h),f)*pow(max(e,0.),1.8)*a*k*1.7; if(b<.012) discard; float s=wisp(n,w); b*=.17+.40*smoothstep(.30,.78,s); gl_FragColor=vec4(tone(q,clamp(s*.55+h*.25-.10+pale*.62,0.,1.)),min(b,.5)); }` })); m.frustumCulled = false; m.renderOrder = 7; into('c').add(m);
  }
  const pos = [], nor = [], dat = [], tint = [], idx = [], N = 26, M = 22;
  for (const [i, d] of drifts.entries()) {
    const at = (s, v) => d.fn(s, v)[0], base = pos.length / 3;
    for (let k = 0; k <= N; k++) for (let l = 0; l <= M; l++) { const s = k / N, v = l / M, [P, a] = d.fn(s, v), e = .01, A = add(at(Math.min(1, s + e), v), at(Math.max(0, s - e), v), -1), B = add(at(s, Math.min(1, v + e)), at(s, Math.max(0, v - e)), -1);
      pos.push(...P); nor.push(...unit(cross(B, A))); dat.push(v * d.across, s * d.along, s, v); tint.push(d.hot, a, i * .37); if (k && l) { const b = base + k * (M + 1) + l; idx.push(b, b - 1, b - M - 1, b - 1, b - M - 2, b - M - 1); } }
  }
  const g = new THREE.BufferGeometry(); for (const [n, a, k] of [['position', pos, 3], ['normal', nor, 3], ['dat', dat, 4], ['tint', tint, 3]]) g.setAttribute(n, new THREE.Float32BufferAttribute(a, k)); g.setIndex(idx);
  const m = new THREE.Mesh(g, new THREE.ShaderMaterial({ transparent: true, depthWrite: false, side: THREE.DoubleSide, uniforms,
    vertexShader: `attribute vec4 dat; attribute vec3 tint; uniform float t; varying vec2 w; varying float e,q,a,ed;
      void main(){ q=tint.x; a=tint.y; vec3 p=position; p.y+=tint.x*.10*sin(dat.y*1.1-t*1.1+dat.x*.7+tint.z*9.); vec4 v=modelViewMatrix*vec4(p,1.); e=abs(dot(normalize(normalMatrix*normal),normalize(-v.xyz)));
        ed=smoothstep(0.,.10,dat.z)*(1.-smoothstep(.86,1.,dat.z))*smoothstep(0.,.07,dat.w)*(1.-smoothstep(.93,1.,dat.w)); w=vec2(dat.x*.42+tint.z,dat.y*.21-t*.26+tint.z*2.3+.05*sin(dat.x*1.9+t*.4)); gl_Position=projectionMatrix*v; }`,
    fragmentShader: `uniform sampler2D n; uniform float k; varying vec2 w; varying float e,q,a,ed; ${look}
      void main(){ float b=ed*a*pow(e,.7)*k; if(b<.015) discard; float s=wisp(n,w); gl_FragColor=vec4(tone(q,s*.7),min(b*(.10+.46*smoothstep(.34,.80,s)),.5)); }` })); m.frustumCulled = false; m.renderOrder = 6; into('c').add(m);
}
const UP1 = [0, 1, 0];

/* ================================================================== camera */
const D2R = Math.PI / 180, V = p => new THREE.Vector3(...p), view0 = () => ({ az: 0, el: 0, d: 20, t: new THREE.Vector3() });
const cam = view0(), home = view0(), near = view0(), q = c => root.querySelector(c), headBox = q('.nh-head'), title = headBox.querySelector('h1'), words = headBox.querySelector('p'), note = q('.nh-foot p'), backBtn = q('.nh-back'), first = [title.textContent, words.textContent, note.textContent];
let focus = null, trial = false, picks = [];                  // the group in close-up, null for the whole roof; the impact check and what is closed in it
const frames = [[[-25.7, 1, 9.6], [25.75, 1, 9.6], [-25.7, 0, 45.5], [25.75, 0, 45.5], [-20.7, 5.4, 13], [20.8, 5.4, 13]].map(V), [[-25.2, .3, 9.5], [25.2, .3, 9.5], [-25.2, .3, 44.5], [25.2, .3, 44.5]].map(V), [[-25.2, 0, 10.6], [-3, 0, 10.6], [-25.2, 0, 34], [-3, 0, 32], [-20, 3, 14]].map(V), [[-25.2, 0, 4.6], [25.2, 0, 4.6], [-34, 0, 53], [25.2, 0, 48.6]].map(V), [[-25, 0, 8], [42, 0, 14], [-25, 0, 46], [42, 0, 40], [-25, 11, 12], [25, 11, 12]].map(V)], on = g => (g.floor || 0) === level && (!g.mode || g.mode === mode);

/* names on the whole roof: pins with a stem of fixed height on screen */
const labelBox = q('.nh-labels'), PIN = { 'Chiller': ['#ffc24b', 58], 'Pumps': ['#ff7a6b', 22], 'Cold water tank': ['#dfe6ec', 26] };
const makePins = L => [...L].sort((a, b) => (a.minor || 0) - (b.minor || 0) || b.pin[2] - a.pin[2]).map(g => {
  const n = document.createElement('a'), [c, h] = g.floor ? [g.hall ? '#9fd3ff' : /^(DB|FPCP)-/.test(g.id) ? '#dfe6ec' : /^(MDB|USMDB|UPS|GMDB|GEN|TX)-/.test(g.id) ? '#ff9d5c' : '#ffc24b', 16] : PIN[g.name] || ['#9fd3ff', 20]; n.className = 'nh-lb' + (g.minor ? ' minor' : '') + (g.floor ? ' unit' : ''); n.href = '#'; n.draggable = false; n.style.setProperty('--c', c); n.innerHTML = g.floor ? `<i></i><span>${g.short}</span>` : `<i></i><span>${g.name}<b>${g.tag}</b>${options.check && g.id.startsWith('TES') ? '<b class="st">charging</b>' : ''}<em>${g.id.startsWith('CHWP') ? 'both stopped' : /^(CH|TES)/.test(g.id) ? 'stopped' : /^DB/.test(g.id) ? 'no power' : 'out'}</em></span>`; n.setAttribute('aria-label', g.hall ? `${g.name}: show it close` : `${g.name} ${g.tag}: show its tags`);
  n.addEventListener('click', ev => { ev.preventDefault(); go(g.at || g); if (!ev.detail) backBtn.focus({ preventScroll: true }); }); labelBox.append(n); return { g, h, n, v: V(g.pin) };
}), LINKED = { id: 'LINK', name: 'Roof link', tag: '', minor: 1, mode: 'c', pin: [0, OVER + .25, a(718, 911)[2]], at: GROUPS.find(g => g.id === 'PIPES-A') }, pins = makePins(options.check ? [...GROUPS, LINKED] : GROUPS), linkPin = pins.find(p => p.g === LINKED);

/* tags in the close-up: a dot on the part, a line and a label. On a phone: numbers in the picture and a list under it. */
const NS = 'http://www.w3.org/2000/svg', svg = (t, o = {}) => { const e = document.createElementNS(NS, t); for (const k in o) e.setAttribute(k, o[k]); return e; };
const wires = svg('svg', { class: 'nh-wires', 'aria-hidden': 'true' }), wireA = svg('path', { class: 'a' }), wireB = svg('path'), dots = svg('g'), tagBox = document.createElement('div'); tagBox.className = 'nh-tags'; wires.append(wireA, wireB, dots); labelBox.append(wires, tagBox);
let rows = [], plan = null, seenKey = '';
function dress() {                                            // words, buttons and labels for the group in close-up, or for the whole level
  root.classList.toggle('in', !!focus); tagBox.textContent = ''; dots.textContent = ''; rows = []; seenKey = ''; const pw = mode === 'p';
  backBtn.hidden = !focus && !touched; backBtn.textContent = focus ? level ? 'Whole floor' : 'Whole roof' : 'Reset view'; for (const p of pins) p.n.hidden = !on(p.g);
  for (const [i, b] of tabs.entries()) { b.setAttribute('aria-pressed', i === level); b.hidden = !pw && i > 1; } modes.forEach((b, i) => b.setAttribute('aria-pressed', (i === 1) === pw)); if (sldBtn) { sldBtn.hidden = !pw; sldBtn.href = '#power' + (focus && options.power && /^(MDB|USMDB|UPS|GMDB|DB|CH|CRAH|PU|TX|GEN)-/.test(focus.id) ? '-' + focus.id : ''); }
  pickWires(); tell(); if (!focus && trial) { title.textContent = 'Impact check'; words.textContent = ''; root.classList.remove('list', 'tight', 'tiny'); return; }
  if (!focus) { [title.textContent, words.textContent, note.textContent] = pw ? [level ? LEVELS[level][1] : first[0], POWERED[level], level < 4 ? 'The way of the cables is simplified. An arrow leads to another level. Illustration, not live readings.' : 'Illustration, not live readings.'] : level ? [LEVELS[level][1], LEVELS[level][2], first[2]] : first; root.classList.remove('list', 'tight', 'tiny'); return; }
  const list = spotsOf(focus), rest = list.filter(k => !ownTag(k.tag)), only = rest.every(k => /^(IV|MV|MTWV|CV|FTV)-/.test(k.tag)), cables = pw && WIRES.filter(w => w.floor === level), mine = new Set(ownSpots(focus).map(k => k.tag)), cin = pw && cables.filter(w => mine.has(w.to)).length, cout = pw && cables.filter(w => mine.has(w.from)).length;
  title.innerHTML = `${focus.name} <span>${focus.tag}</span>`; words.textContent = pw ? focus.pw && focus.pw.words || focus.words || options.about && options.about(focus.id) || (cout ? `${[cin && `${cin} cable${cin > 1 ? 's' : ''} in`, `${cout} out`].filter(Boolean).join(', ')}.` : cin > 1 ? 'Two supplies, one from each side.' : cin ? 'One supply.' : '') : focus.words ? focus.words : focus.hall ? '50 racks, two cold aisles. Blue: cold air, about 24 °C. Orange: hot air, about 36 °C.' : `${focus.tag[0].toUpperCase() + focus.tag.slice(1)}: ${rest.length ? `${rest.length} valves${only ? '' : ' and sensors'}. ` : ''}Tap a tag to open its page.`;
  if (!trial) note.textContent = !pw && focus.hall === 1 ? 'Illustration: air paths and aisle doors are assumed.' : 'Illustration, not live readings.'; else words.textContent = pw ? 'Tap a label to switch it off.' : focus.hall ? 'Tap a cooling unit to stop it.' : focus.id.startsWith('PIPES') ? 'Tap a valve to close it.' : 'Tap a valve to close it, or the machine to stop it.';
  rows = list.filter(k => !trial || /^IV-|-WC-|^GUI-/.test(k.tag)).map(k => {      // the impact check works with hand valves, boards and machines
    const n = document.createElement(trial ? 'button' : 'a'), c = svg('circle', { r: 4.5 }), x = svg('text', { 'text-anchor': 'middle', dy: '.35em' }), own = ownTag(k.tag) && !('feed' in k); n.className = 'nh-tag' + (own ? ' own' : ''); n.draggable = false;
    if (trial) { n.type = 'button'; n.addEventListener('click', () => act(k.tag)); } else { n.href = options.page ? options.page(k.tag) : '#' + k.tag; if (options.blank) { n.target = '_blank'; n.rel = 'noopener'; } }
    n.innerHTML = `<i></i><small>${'feed' in k ? /^MDB/.test(k.tag) && /^MDB/.test(focus.id) ? 'Tie to' : 'Fed by' : kindName(k.tag)}</small><b>${k.feed ? k.feed + ', ' : ''}${k.tag}</b>`; tagBox.append(n); dots.append(c, x); const r = { tag: k.tag, n, c, nt: x, v: V(k.p), own };
    for (const [e, on] of [['mouseenter', 1], ['mouseleave', 0], ['focus', 1], ['blur', 0]]) n.addEventListener(e, () => hot(on ? r : null)); return r;
  });
  if (trial) mark();
}
const kindName = t => NAMES[t.split('-')[0]] || MORE[t.split('-')[0]] || '', POWERED = ['Every chiller has two supplies: orange from side A, violet from side B.', 'Orange cables are side A, violet cables are side B. Every rack takes both.', ...LEVELS.slice(2).map(l => l[2])];
function hot(r) { for (const k of rows) { k.n.classList.toggle('hot', k === r); k.c.classList.toggle('hot', k === r); } }

const ABOVE = matchMedia('(max-width:760px),(max-aspect-ratio:1/1)');
let W = 0, H = 0, sized = '', lid = 0, keepOff = null;                                     // lid: labels stay below this line while the title is showing
const dirOf = (az, el) => new THREE.Vector3(Math.cos(az) * Math.cos(el), Math.sin(el), Math.sin(az) * Math.cos(el)), axes = (az, el) => { const d = dirOf(az, el), r = new THREE.Vector3(d.z, 0, -d.x).normalize(); return [d, r, new THREE.Vector3().crossVectors(d, r)]; };
const north = () => mode === 'p' && !level;                   // the breakers and cables of the roof are on its north side
const frameNo = () => level + (trial ? 10 : 0) + (mode === 'p' ? 20 : 0);
function layout() {
  W = canvas.clientWidth; H = canvas.clientHeight; if (!W || !H) return;
  if (sized !== W + 'x' + H + '@' + ratio) { sized = W + 'x' + H + '@' + ratio; renderer.setPixelRatio(ratio); renderer.setSize(W, H, false); }
  const a = W / H, tall = a < .8; camera.aspect = a; camera.fov = tall ? 34 : 25; camera.updateProjectionMatrix();
  if (focus) { root.classList.toggle('list', W < 620); root.classList.remove('tight', 'tiny'); }
  root.style.setProperty('--foot', q('.nh-foot').offsetHeight + 'px'); keepOff = null;
  const at = root.getBoundingClientRect(), rel = c => { const r = q(c).getBoundingClientRect(); return { top: r.top - at.top, bottom: r.bottom - at.top, right: r.right - at.left }; }, head = rel('.nh-head'), foot = rel('.nh-foot'), over = ABOVE.matches;      // over: the words stand above the picture, not beside it
  if (!over && !focus && !trial) { const m = rel('.nh-mode'), l = rel('.nh-level'); keepOff = { l: 0, r: Math.max(m.right, l.right) + 4, t: (options.power ? m : l).top - 6, b: H }; }
  if (!focus || home.d === 20 || home.of !== frameNo()) whole(tall, head, foot, over); if (focus) { shelve(head, foot, over); closeUp(); }
}
function whole(tall, head, foot, over) {                      // the whole roof beside the title and the buttons
  const a = W / H; home.of = frameNo(); home.az = (north() ? tall ? -154 : -118 : tall && trial ? 80 : level ? tall ? 0 : 64 : tall ? 14 : 66) * D2R; home.el = (tall && trial ? 52 : level ? tall ? 60 : 46 : tall ? 46 : north() ? 40 : 36) * D2R; lid = over ? head.bottom - 2 : -2;      // on a phone the check leaves a low window: the long side lies across it
  const side = trial && !over, x1 = tall ? .97 : .94, x0 = side ? 2 * (head.right + 24) / W - 1 : -x1; let y1 = over ? 1 - 2 * (head.bottom + 14) / H : .95, y0 = over ? -1 + 2 * (H - foot.top + 12) / H : -.92;
  const least = trial ? .8 : 1.05; if (y1 - y0 < least) { y1 = Math.min(.95, Math.max(y1, y0 + least)); y0 = y1 - least; }   // very short windows: let the picture run under the words
  const mine = pins.filter(p => on(p.g)); for (const p of mine) { p.minor = p.g.minor && !(trial && /^PIPES/.test(p.g.id)) && !(p === linkPin && !over) || trial && over && /^TES/.test(p.g.id) && !p.n.classList.contains('dead'); p.n.classList.toggle('minor', !!p.minor); p.n.classList.remove('bare'); p.stem = Math.round(p.h * (over ? .8 : 1) * Math.min(1, H / 700)); p.now = 0; p.w = p.n.lastChild.offsetWidth; }
  const spots = frames[level].map(v => [v, 0, 0]).concat(mine.filter(p => !p.minor).map(p => [p.v, 0, Math.min(.3 * (y1 - y0), 2 * (p.stem + 36) / H), tall ? 0 : p.w / W]));
  const [d, r, u] = axes(home.az, home.el), tv = Math.tan(camera.fov * D2R / 2), th = tv * a, T = new THREE.Vector3(0, 1, 27); let D = 80;
  for (let k = 0; k < 16; k++) {                                // size and centre the model inside the free area
    let a0 = 9, a1 = -9, b0 = 9, b1 = -9; for (const [p, ex, ey, ew = 0] of spots) { const e = p.clone().sub(T), z = D - e.dot(d), X = e.dot(r) / z / th, Y = e.dot(u) / z / tv; a0 = Math.min(a0, X - ex); a1 = Math.max(a1, X + ew); b0 = Math.min(b0, Y); b1 = Math.max(b1, Y + ey); }
    D *= Math.pow(Math.max((a1 - a0) / (x1 - x0), (b1 - b0) / (y1 - y0)), .8);
    T.addScaledVector(r, ((a0 + a1) / 2 - (x0 + x1) / 2) * D * th * .8).addScaledVector(u, ((b0 + b1) / 2 - (y0 + y1) / 2) * D * tv * .8);
  }
  home.d = D; home.t.copy(T);
}
function shelve(head, foot, over) {                           // where the labels of the close-up may stand, and what is left for the picture
  const n = rows.length, list = W < 620, size = c => { root.classList.remove('list', 'tight', 'tiny'); if (c) root.classList.add(c); return [Math.max(...rows.map(r => r.w = r.n.offsetWidth)), Math.max(...rows.map(r => r.n.offsetHeight))]; }, y0 = over ? head.bottom + 8 : 14, y1 = over ? foot.top - 10 : H - 14;
  for (const r of rows) r.n.style.width = '';
  if (list) {
    size('list'); const c = Math.max(1, Math.min(3, Math.floor((W - 12) / 158))), k = Math.ceil(n / c), h = Math.max(24, Math.min(38, (y1 - y0) * .52 / k)), w = (W - 24 - 8 * (c - 1)) / c, top = y1 - k * h;
    plan = { list, free: [30, y0 + 26, W - 30, top - 26], stay: [13, y0 + 4, W - 13, top - 14] }; rows.forEach((r, i) => { r.X = 12 + Math.floor(i / k) * (w + 8); r.Y = top + (i % k) * h; r.n.style.width = w + 'px'; r.n.style.height = h - 4 + 'px'; r.cx = null; });
  } else {
    const L1 = over ? y1 : head.top - 14; let w, h, cap, gap = 6; for (const c of ['', 'tight', 'tiny']) { [w, h] = size(c); gap = c === 'tiny' ? 2 : 6; cap = [Math.floor((L1 - y0 + gap) / (h + gap)), Math.floor((y1 - y0 + gap) / (h + gap))]; if (trial && n <= cap[1]) { cap[0] = 0; break; } /* in the check all labels stand on the right, clear of the result */ if (cap[0] + cap[1] >= n && (c || cap[1] * 2 >= n - 1)) break; }
    for (const r of rows) r.n.style.height = ''; const x = [16 + w, W - 16 - w]; plan = { x, top: [y0, y0], bot: [L1, y1], cap, h, gap, free: [Math.max(x[0] + 34, over ? 0 : Math.min(W * .3, head.right - 10)), y0 + 22, x[1] - 34, y1 - 22] };
  }
  for (const r of rows) { r.side = null; r.cx = r.cy = null; } seenKey = '';
}
function closeUp() {                                          // camera for the group: its tags inside the free part, the machine itself may run to the edge
  const [x0, y0, x1, y1] = plan.free, wide = (x1 - x0) / Math.max(1, y1 - y0) > .8, pw = mode === 'p' && focus.pw || {}, [az, el] = (wide ? pw.wide || focus.wide : pw.tall || focus.tall) || [60, 40], [d, r, u] = axes(near.az = az * D2R, near.el = el * D2R), tv = Math.tan(camera.fov * D2R / 2), th = tv * W / H;
  const F = [x0 / W * 2 - 1, 1 - y1 / H * 2, x1 / W * 2 - 1, 1 - y0 / H * 2], E = plan.list ? [-.96, F[1], .96, F[3]] : [-.98, -.97, .98, .97], pts = rows.map(k => [k.v, F]).concat((pw.see || focus.see || []).map(p => [V(p), focus.hall ? [F[0], plan.list ? F[1] : -.95, F[2], F[3]] : E])), T = rows.reduce((t, k) => t.addScaledVector(k.v, 1 / rows.length), new THREE.Vector3()); let D = 18;
  for (let k = 0; k < 30; k++) {
    let a0 = 1e9, a1 = -1e9, b0 = 1e9, b1 = -1e9; for (const [p, B] of pts) { const e = p.clone().sub(T), z = Math.max(.5, D - e.dot(d)), X = e.dot(r) / z / th, Y = e.dot(u) / z / tv; a0 = Math.min(a0, X - B[0] + F[0]); a1 = Math.max(a1, X - B[2] + F[2]); b0 = Math.min(b0, Y - B[1] + F[1]); b1 = Math.max(b1, Y - B[3] + F[3]); }
    D = Math.min(70, Math.max(trial || mode === 'p' ? 9 : 6, D * Math.pow(Math.max((a1 - a0) / (F[2] - F[0]), (b1 - b0) / (F[3] - F[1])), .8)));
    T.addScaledVector(r, ((a0 + a1) / 2 - (F[0] + F[2]) / 2) * D * th * .8).addScaledVector(u, ((b0 + b1) / 2 - (F[1] + F[3]) / 2) * D * tv * .8);
  }
  near.d = D; near.t.copy(T);
}

let glide = 0, from = null, touched = false, playing = true, clock = 0, intro = playing ? 0 : 1, sway = 0, busy = false;
const ease = x => x * x * x * (x * (6 * x - 15) + 10);
function place() {
  let { az, el, d } = cam, t = cam.t;
  if (!touched) {
    if (focus) ({ az, el, d, t } = near);
    else {
      az = home.az + Math.sin(sway * .16) * 9 * D2R; el = home.el + Math.sin(sway * .11) * 2.2 * D2R; d = home.d; t = home.t;
      if (intro < 1) { const k = ease(intro), a = 62 * D2R, b = 9 * D2R, start = new THREE.Vector3(-18.6, 2.1, 25); az = a + (az - a) * k; el = b + (el - b) * k; d = Math.exp(Math.log(W < H ? 24 : 18) * (1 - k) + Math.log(d) * k); t = start.lerp(home.t, k); }
    }
    if (glide > 0) {                                            // a true zoom: the aim moves in step with the distance, so the machine grows in its place instead of sweeping past
      const x = 1 - glide, k = x * x * (3 - 2 * x), turnBy = Math.atan2(Math.sin(az - from.az), Math.cos(az - from.az)), d1 = Math.exp(Math.log(from.d) * (1 - k) + Math.log(d) * k), far = Math.abs(from.d - d) > .25 * Math.max(from.d, d);
      t = from.t.clone().lerp(t, far ? (from.d - d1) / (from.d - d) : k); az = from.az + turnBy * k; el = from.el + (el - from.el) * k; d = d1;
    }
    Object.assign(cam, { az, el, d }); if (t !== cam.t) cam.t.copy(t);
  }
  root.classList.toggle('near', !focus && touched && cam.d < home.d * .75);
  camera.position.copy(cam.t).addScaledVector(dirOf(cam.az, cam.el), cam.d); camera.lookAt(cam.t); camera.updateMatrixWorld();
}
let turning = 0;
let fade = 0;                                                 // 0 = whole floor, 1 = close-up: the walls step back so nothing hides behind them
function walls() { const to = focus ? focus.hall ? .12 : 1 : 0; fade = glide > 0 && from ? (from.fade || 0) + (to - (from.fade || 0)) * (1 - glide) : to; mats.glass.opacity = .58 - .36 * fade; mats.cap.opacity = .95 - .65 * fade; mats.leaf.opacity = .55 - .3 * fade; flowAir.k.value = focus ? 1.2 - .6 * fade : 1.65 - .5 * fade; }
const flowAir = { t: air.t, n: air.n, k: { value: 1 } };
function pose(lv, md) {                                       // brings a level and one of its two pictures on
  mode = md; openLevel(lv); level = lv; levels.forEach((w, i) => { w.visible = i === lv; for (const l of 'cp') if (w.userData[l]) w.userData[l].visible = l === md; }); current(); renderer.shadowMap.needsUpdate = true;
}
function go(g, quiet, lv = g ? g.floor || 0 : level, md = g && g.mode || (lv > 1 ? 'p' : mode)) {        // bring a group close, or go back to the whole level; another level or the other picture comes in with a short fade
  if (lv !== level || md !== mode) {
    const stay = lv === level && g === focus; clearTimeout(turning); root.classList.add('turn'); turning = setTimeout(() => {
      const here = { az: cam.az, el: cam.el, d: cam.d, t: cam.t.clone(), fade }; pose(lv, md); focus = g; intro = 1; last = 0; if (!stay) touched = false; if (!touched) sway = 0; dress(); layout(); glide = touched ? 0 : g || stay ? 1 : 0; const to = g ? near : home, far = Math.abs(Math.atan2(Math.sin(here.az - to.az), Math.cos(here.az - to.az))) > 1; from = !stay ? { az: home.az, el: home.el, d: home.d, t: home.t.clone() } : far ? { az: to.az + .3, el: to.el, d: to.d * 1.12, t: to.t.clone() } : here;
      if (!quiet && options.moved) options.moved(name()); draw(); requestAnimationFrame(() => root.classList.remove('turn'));
    }, ended || asleep ? 0 : 180); return;
  }
  clearTimeout(turning); root.classList.remove('turn'); if (g === focus && !touched) return; const was = focus; from = { az: cam.az, el: cam.el, d: cam.d, t: cam.t.clone(), fade }; focus = g; touched = false; intro = 1; sway = 0; glide = 1; last = 0;
  dress(); layout(); if (g !== was && !quiet && options.moved) options.moved(name()); draw();
}

const name = () => { const n = focus ? focus.id : LEVELS[level][0]; return mode === 'p' && (focus ? !focus.mode : level < 2) ? 'power' + (n && '-' + n) : n; }, levelOf = id => Math.max(0, LEVELS.findIndex(l => l[0] && l[0] === String(id).toLowerCase()));
const aim = to => { const [m, id] = asked(to), g = byId(id), lv = g ? g.floor || 0 : levelOf(id); return [g, lv, g && g.mode || (options.power && lv > 1 ? 'p' : m || 'c')]; };      // an address -> what to show, on which level, in which picture
const P0 = new THREE.Vector3(), onScreen = v => { P0.copy(v).project(camera); return [(P0.x + 1) / 2 * W, (1 - P0.y) / 2 * H, P0.z < 1]; };
function label() { if (focus) tags(); else names(); }
function names() {
  if (linkPin) { const to = root.classList.contains('near') ? Math.min(11.5, Math.max(-11.5, cam.t.x)) : 0, x = linkPin.v.x; linkPin.v.x = playing && Math.abs(to - x) > .02 ? x + (to - x) * .12 : to; }      // the link is 30 m long: from near, its name stays in the part one looks at
  for (const m of marks) { const [x, y, front] = onScreen(m.v), ok = on(m.g) && front && glide < .4 && !(m.pin && m.pin.n.style.opacity === '1' && !m.pin.n.classList.contains('bare')); /* a machine with its name in red needs no cross */ m.n.style.transform = `translate(${x.toFixed(1)}px,${y.toFixed(1)}px)`; m.n.style.opacity = ok ? 1 : 0; }
  const done = keepOff ? [keepOff] : [], eyes = level ? pins.filter(p => on(p.g)).map(p => { const [x, y] = onScreen(p.v); return { p, l: x - 7, r: x + 7, t: y - 7, b: y + 7 }; }) : [];
  for (const p of pins) if (on(p.g)) {
    const [x, y, front] = onScreen(p.v), ok = front && x > 0 && x < W && y > 0 && y < H + 40 && (touched || intro > .82) && glide < .4, top = root.classList.contains('near') ? -2 : lid;
    if (p.g.floor) {                                            // units stand close together: the name goes beside its dot, on the first free side
      const spot = c => { const l = c < 2 ? x + (c ? 13 : -13 - p.w) : x - p.w / 2, t = c < 2 ? y - 13 : c === 2 ? y - 40 : y + 13; return { l, r: l + p.w, t, b: t + 26 }; }, free = b => b.l > 4 && b.r < W - 4 && b.t > top && done.concat(eyes.filter(e => e.p !== p)).every(d => b.r + 4 < d.l || b.l - 4 > d.r || b.b + 2 < d.t || b.t - 1 > d.b);
      const c = ok && !(mode === 'p' && /^CRAH/.test(p.g.id) && !root.classList.contains('near')) ? [p.side || 0, 0, 1, 2, 3].find(c => free(spot(c))) : undefined, b = spot(c || 0); if (c !== undefined) { p.side = c; done.push(b); }
      p.n.style.transform = `translate(${x.toFixed(1)}px,${y.toFixed(1)}px)`; p.n.style.setProperty('--h', (y - b.b).toFixed(1) + 'px'); p.n.lastChild.style.transform = `translateX(${(b.l - x).toFixed(1)}px)`; p.n.classList.toggle('bare', ok && c === undefined); p.n.style.opacity = ok ? 1 : 0; p.n.style.visibility = ok ? '' : 'hidden'; continue;
    }
    const left = Math.min(W - 8 - p.w, Math.max(8, x - p.w / 2)); let h = p.stem, hit = false;
    if (ok) for (const b of done) if (left < b.r + 6 && left + p.w > b.l - 6 && y - h > b.t - 6 && y - h - 32 < b.b + 6) { hit = true; h = y - b.t + 6; }
    const bare = p.minor && (!root.classList.contains('near') || hit), show = ok && (bare || y - h - 32 >= top); if (ok && !bare && show) done.push({ l: left, r: left + p.w, t: y - h - 32, b: y - h });
    p.now = p.now && playing ? p.now + (h - p.now) * .2 : h;
    p.n.style.transform = `translate(${x.toFixed(1)}px,${y.toFixed(1)}px)`; p.n.style.setProperty('--h', (bare ? 0 : p.now).toFixed(1) + 'px'); p.n.lastChild.style.transform = `translateX(${(left - x).toFixed(1)}px)`; p.n.classList.toggle('bare', !!bare); p.n.style.opacity = show ? 1 : 0; p.n.style.visibility = show ? '' : 'hidden';
  }
}

/* close-up labels: two columns beside the picture, joined to their parts by lines that are short and do not cross */
const meet = (a, A, b, B, X) => { const s = (p, P, r, R, k, K) => (r - p) * (K - P) - (R - P) * (k - p), o = (u, v) => u > 0 !== v > 0; return o(s(a.x, a.y, X, A, b.x, b.y), s(a.x, a.y, X, A, X, B)) && o(s(b.x, b.y, X, B, a.x, a.y), s(b.x, b.y, X, B, X, A)); };
function heights(L, k) {                                      // label heights in one column: as near to the parts as possible without overlapping
  const st = plan.h + plan.gap, lo = plan.top[k] + plan.h / 2, hi = Math.max(lo, plan.bot[k] - plan.h / 2 - (L.length - 1) * st), B = [], out = [];
  L.forEach((r, i) => { B.push([r.y - i * st, 1]); while (B.length > 1 && B[B.length - 2][0] / B[B.length - 2][1] > B[B.length - 1][0] / B[B.length - 1][1]) { const e = B.pop(), p = B[B.length - 1]; p[0] += e[0]; p[1] += e[1]; } });
  for (const [s, n] of B) for (let j = 0; j < n; j++) out.push(Math.min(hi, Math.max(lo, s / n)) + out.length * st); return out;
}
function cost(S, keep) {
  let c = 0; for (const k of [0, 1]) {
    const L = rows.filter((r, i) => S[i] === k).sort((a, b) => a.y - b.y || a.x - b.x), X = plan.x[k]; if (L.length > plan.cap[k]) c += 5000 * (L.length - plan.cap[k]); const Y = heights(L, k);
    for (let i = 0; i < L.length; i++) { const dy = Y[i] - L[i].y; c += Math.hypot(X - L[i].x, dy) + Math.abs(dy) * .8; for (let j = Math.max(0, i - 5); j < i; j++) if (meet(L[j], Y[j], L[i], Y[i], X)) c += 90; if (keep) { L[i].k = k; L[i].Y = Y[i]; } }
  }
  return c;
}
function solve() {
  const fresh = rows[0].side === null, mid = (plan.x[0] + plan.x[1]) / 2, S = rows.map(r => fresh ? +(r.x > mid) : r.side), hold = fresh ? 1 : 24; let best = cost(S);
  for (let pass = 0; pass < (fresh ? 8 : 2); pass++) {
    let better = false; const attempt = f => { f(); const c = cost(S); if (c + hold < best) { best = c; better = true; return; } f(); };
    for (let i = 0; i < S.length; i++) attempt(() => { S[i] ^= 1; }); for (let i = 0; i < S.length; i++) for (let j = 0; j < i; j++) if (S[i] !== S[j]) attempt(() => { S[i] ^= 1; S[j] ^= 1; });
    if (!better) break;
  }
  cost(S, true); rows.forEach((r, i) => { r.side = S[i]; });
}
function spread() {                                           // phone: number badges beside their parts, pushed apart so each can be tapped
  const [x0, y0, x1, y1] = plan.stay, D = Math.min(24, Math.sqrt((x1 - x0) * (y1 - y0) / rows.length) * .8); for (const r of rows) if (r.cx === null) { r.cx = r.x; r.cy = r.y - 12; }
  for (let k = 0; k < 60; k++) { for (const r of rows) { r.cx += (r.x - r.cx) * .06; r.cy += (r.y - 12 - r.cy) * .06; }
    for (let i = 0; i < rows.length; i++) for (let j = 0; j < i; j++) { const a = rows[i], b = rows[j]; let dx = a.cx - b.cx, dy = a.cy - b.cy, l = Math.hypot(dx, dy); if (l >= D) continue; if (l < .01) { dx = .1 * (i - j); dy = -.1; l = Math.hypot(dx, dy); } const m = (D - l) / l * .5; a.cx += dx * m; a.cy += dy * m; b.cx -= dx * m; b.cy -= dy * m; }
    for (const r of rows) { r.cx = Math.min(x1, Math.max(x0, r.cx)); r.cy = Math.min(y1, Math.max(y0, r.cy)); } }
}
function tags() {
  const on = glide < .35; labelBox.classList.toggle('on', on); const key = on + cam.t.toArray().concat(cam.az, cam.el, cam.d, W, H).map(v => typeof v === 'number' ? v.toFixed(4) : v).join(); if (key === seenKey && !busy) return; const moved = key !== seenKey; seenKey = key; busy = false;
  if (moved) { for (const r of rows) { const [x, y, front] = onScreen(r.v); r.x = x; r.y = y; r.ok = front && x > 0 && x < W && y > 0 && y < H; }
    if (plan.list) { if (!rows[0].num) [...rows].sort((a, b) => (b.own - a.own) || a.y - b.y || a.x - b.x).forEach((r, i) => { r.num = i + 1; }); const o = [...rows].sort((a, b) => a.num - b.num), spots = o.map((r, i) => [rows[i].X, rows[i].Y]); if (!plan.set) { plan.set = 1; o.forEach((r, i) => { [r.X, r.Y] = spots[i]; r.n.firstChild.textContent = r.bad ? '✕' : r.num; tagBox.append(r.n); }); } spread(); } else solve(); }
  let A = ''; const N = v => v.toFixed(1);
  for (const r of rows) {
    if (plan.list) { r.n.style.transform = `translate(${N(r.X)}px,${N(r.Y)}px)`; r.c.setAttribute('cx', N(r.cx)); r.c.setAttribute('cy', N(r.cy)); r.c.setAttribute('r', 9.5); r.nt.setAttribute('x', N(r.cx)); r.nt.setAttribute('y', N(r.cy)); r.nt.textContent = r.bad ? '✕' : r.num; if (r.ok) A += `M${N(r.cx)} ${N(r.cy)}L${N(r.x)} ${N(r.y)}`; r.c.style.opacity = r.nt.style.opacity = r.ok ? 1 : 0; continue; }
    const X = plan.x[r.k], tx = r.k ? X : X - r.w, k = r.cx === null || !on ? 1 : .24; r.cx = r.cx === null ? tx : r.cx + (tx - r.cx) * k; r.cy = r.cy === null ? r.Y : r.cy + (r.Y - r.cy) * k; if (Math.abs(tx - r.cx) + Math.abs(r.Y - r.cy) > .3) busy = true;
    r.n.style.transform = `translate(${N(r.cx)}px,${N(r.cy - plan.h / 2)}px)`; r.n.classList.toggle('off', !r.ok); r.c.setAttribute('cx', N(r.x)); r.c.setAttribute('cy', N(r.y)); r.c.setAttribute('r', r.own ? 6 : 4.5); r.nt.textContent = ''; r.c.style.opacity = r.ok ? 1 : 0;
    if (r.ok) { const e = r.k ? r.cx : r.cx + r.w, s = r.k ? -12 : 12; A += `M${N(e)} ${N(r.cy)}h${s}L${N(r.x)} ${N(r.y)}`; }
  }
  wireA.setAttribute('d', A); wireB.setAttribute('d', A);
}

/* touch, mouse, wheel, keys */
const keepIn = () => { cam.el = Math.min(86 * D2R, Math.max(2 * D2R, cam.el)); cam.d = Math.min(home.d * 1.5, Math.max(2.2, cam.d)); cam.t.set(Math.min(level === 4 ? 42 : 25, Math.max(-25, cam.t.x)), Math.min(5, Math.max(level === 4 ? -2 : .2, cam.t.y)), Math.min(45, Math.max(10, cam.t.z))); };
const grab = () => {
  if (focus && cam.d > near.d * 1.3) { pts.clear(); two = null; return go(null); }                // zoomed out far enough: back to the whole roof by itself
  touched = true; glide = 0; backBtn.hidden = false; draw(); };
backBtn.addEventListener('click', () => { if (focus) go(null); else { touched = false; intro = 1; sway = 0; glide = 1; last = 0; from = { az: cam.az, el: cam.el, d: cam.d, t: cam.t.clone() }; backBtn.hidden = true; draw(); } canvas.focus({ preventScroll: true }); });
root.addEventListener('keydown', ev => { if (ev.key === 'Escape' && focus) { go(null); canvas.focus({ preventScroll: true }); } });
const ray = new THREE.Raycaster(), bodyOf = g => [g, new THREE.Box3(V(g.box[0]), V(g.box[1]))], bodies = [GROUPS.filter(g => g.box).map(bodyOf).concat([[null, new THREE.Box3(new THREE.Vector3(-16.53, 0, 17.3), new THREE.Vector3(16.5, BLOCK, 27.51))]]), []];
addPins = lv => { const L = GROUPS.filter(g => g.floor === lv); pins.push(...makePins(L)); bodies[lv] = L.map(bodyOf); };
const tagAt = (x, y, far) => { let b = null, m = far; for (const r of rows) if (r.ok) { const l = plan.list ? Math.hypot(r.cx - x, r.cy - y) : Math.hypot(r.x - x, r.y - y); if (l < m) { m = l; b = r; } } return b; };
function groupAt(x, y) {                                      // the machine under the finger, or else the nearest tagged part
  ray.setFromCamera({ x: x / W * 2 - 1, y: 1 - y / H * 2 }, camera); let g, m = 1e9; for (const [k, b] of bodies[level]) if (!k || on(k)) { const h = ray.ray.intersectBox(b, P0); if (h) { const l = h.distanceTo(camera.position); if (l < m) { m = l; g = k; } } } if (g) return g;
  let n = null; m = 26; for (const k of GROUPS) if (on(k)) for (const s of k.spots) { const [a, b, front] = onScreen(s.v || (s.v = V(s.p))), l = Math.hypot(a - x, b - y); if (front && l < m && (g === undefined || s.v.distanceTo(camera.position) < P0.copy(s.v).distanceTo(camera.position) + 1)) { m = l; n = k; } } return n;
}
const pts = new Map(); let two = null, down = null;
canvas.addEventListener('pointerdown', ev => { canvas.setPointerCapture(ev.pointerId); pts.set(ev.pointerId, [ev.clientX, ev.clientY]); two = null; down = pts.size === 1 && !ev.button ? { x: ev.clientX, y: ev.clientY, t: ev.timeStamp } : null; });
canvas.addEventListener('pointermove', ev => {
  const p = pts.get(ev.pointerId), at = canvas.getBoundingClientRect(); if (!p) { if (ev.pointerType === 'mouse' && glide <= 0) { const x = ev.clientX - at.left, y = ev.clientY - at.top, r = focus && tagAt(x, y, 18); if (focus) hot(r || null); canvas.style.cursor = r || (g => g && g !== focus)(groupAt(x, y)) ? 'pointer' : ''; } return; }
  if (down) { if (Math.hypot(ev.clientX - down.x, ev.clientY - down.y) < 7) return; down = null; p[0] = ev.clientX; p[1] = ev.clientY; } const dx = ev.clientX - p[0], dy = ev.clientY - p[1]; p[0] = ev.clientX; p[1] = ev.clientY;
  const pan = (x, y) => { const k = 2 * cam.d * Math.tan(camera.fov * D2R / 2) / H, r = new THREE.Vector3().setFromMatrixColumn(camera.matrix, 0), u = new THREE.Vector3().setFromMatrixColumn(camera.matrix, 1); cam.t.addScaledVector(r, -x * k).addScaledVector(u, y * k); };
  if (pts.size === 1) { if (ev.shiftKey || ev.buttons === 2) pan(dx, dy); else { cam.az += dx * .0052; cam.el += dy * .0044; } }
  else { const [a, b] = [...pts.values()], s = Math.hypot(a[0] - b[0], a[1] - b[1]), c = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2]; if (two) { cam.d *= two.s / s; pan(c[0] - two.c[0], c[1] - two.c[1]); } two = { s, c }; }
  keepIn(); grab();
});
for (const t of ['pointerup', 'pointercancel']) canvas.addEventListener(t, ev => {
  pts.delete(ev.pointerId); two = null; const d = down; down = null; if (!d || t !== 'pointerup' || ev.timeStamp - d.t > 700 || glide > .3 || (!focus && intro < .82 && !touched)) return;
  const at = canvas.getBoundingClientRect(), x = ev.clientX - at.left, y = ev.clientY - at.top, r = focus && tagAt(x, y, ev.pointerType === 'mouse' ? 18 : 24); if (r) return r.n.click(); const g = groupAt(x, y); if (g && g !== focus) go(g);
});
canvas.addEventListener('contextmenu', ev => ev.preventDefault());
canvas.addEventListener('wheel', ev => { ev.preventDefault(); if (glide > .04) return; cam.d *= Math.exp(Math.sign(ev.deltaY) * Math.min(.18, Math.abs(ev.deltaY) * .0014)); keepIn(); grab(); }, { passive: false });
canvas.addEventListener('keydown', ev => { const k = { ArrowLeft: [.09, 0, 1], ArrowRight: [-.09, 0, 1], ArrowUp: [0, .06, 1], ArrowDown: [0, -.06, 1], '+': [0, 0, .88], '=': [0, 0, .88], '-': [0, 0, 1.14] }[ev.key]; if (!k) return; ev.preventDefault(); cam.az += k[0]; cam.el += k[1]; cam.d *= k[2]; keepIn(); grab(); });

/* ============================================================== impact check
   Close a valve or stop a machine: the levers turn, the fans stop and the arrows show where the water goes now. What still has cooling and how the water runs
   comes from options.check. The same model gives the arrows of the normal picture, with nothing closed. */
const ask = options.check, usual = ask ? ask([]) : null, state = [], marks = [], EPS = .004, SEEN = .015, LINK = .04; let now = usual, since = -9, swinging = false;
const sum = (w, r) => w ? w.split(' ').reduce((t, k) => t + (k[0] === '-' ? -(r.q[k.slice(1)] || 0) : r.q[k] || 0), 0) : 0;
function amount(w) {                                          // [water now, water in normal running]. A trickle in a line that normally stands still doesn't count, least of all in the link on the roof.
  if (!usual) return w && !/^IV-1F-\d-CHWB|MV-|^-IV-RF-\d-CHWR-02$/.test(w) ? [.5, .5] : [0, 0];
  const r = sum(w, usual), v = sum(w, now), same = Math.abs(r) > EPS && v * r > 0; return [Math.abs(v) > (same ? EPS : /RF-1-CHW(S-07|R-10)$/.test(w) ? LINK : SEEN) ? v : 0, Math.abs(r) > EPS ? r : 0];
}
const newWay = w => { const [v, r] = amount(w); return v !== 0 && v * r <= 0; };
function stream(jump) {                                       // hands the new speeds and colours to the arrows; they go on from where they are
  const s = Math.max(0, clock - since), k = Math.min(1, s / TURN), e = k * k * (3 - 2 * k);
  WAYS.forEach((w, i) => {
    const [v, r] = amount(w), speed = v ? Math.sign(v) * Math.min(1.6, Math.max(.5, .95 * Math.sqrt(Math.abs(v / (r || .5))))) : 0, c = newWay(w) ? 1 : 0, o = state[i]; if (!o) { state[i] = [0, speed, speed, c, c]; return; }
    const p = o[0] + o[1] * s + (o[2] - o[1]) * (s < TURN ? TURN * (k ** 3 - .5 * k ** 4) : s - .5 * TURN); state[i] = [p - Math.floor(p), jump ? speed : o[1] + (o[2] - o[1]) * e, speed, jump ? c : o[4], c];
  });
  since = clock; for (const f of FLOWS) { const a = f.way.array; for (let i = 0, j = 0; i < f.of.length; i++) { const o = state[f.of[i]]; a[j++] = o[0]; a[j++] = o[1]; a[j++] = o[2]; a[j++] = o[3] + 2 * o[4]; } f.way.needsUpdate = true; } lanes();
  want[0] = now && now.off.has('CH-WC-01') ? 0 : 1; want[1] = now && now.off.has('CH-WC-02') ? 0 : 1; swinging = true; if (jump) levers(9);
}
function levers(dt) {                                         // hand levers on their way to open or closed
  let busy = false; for (const h of hands) { let some = false; for (const l of h.list) { const t = LEVERS[l].tag, d = (t && now && !now.open(t) ? 1 : 0) - turns[l]; if (d) { turns[l] = Math.abs(d) <= dt / .9 ? turns[l] + d : turns[l] + Math.sign(d) * dt / .9; some = true; } } if (some) { swing(h); busy = true; } }
  if (swinging && !busy) { swinging = false; renderer.shadowMap.needsUpdate = true; }
}

/* from far the arrows on a pipe are too small to read, so arrowheads of a fixed size run along the pipes that changed */
const HEADS = 260, herd = (() => {
  const g = new THREE.InstancedBufferGeometry(), A = [[0, 1], [-.84, -.78], [0, -.38], [.84, -.78]], at = (n, k) => { const a = new THREE.InstancedBufferAttribute(new Float32Array(HEADS * k), k).setUsage(THREE.DynamicDrawUsage); g.setAttribute(n, a); return a; };
  g.setAttribute('position', new THREE.Float32BufferAttribute([...A.flatMap(([x, y]) => [x * 1.62, (y + .1) * 1.55 - .1, 0]), ...A.flatMap(([x, y]) => [x, y, 1])], 3)); g.setIndex([0, 1, 2, 0, 2, 3, 4, 5, 6, 4, 6, 7]); const o = at('o', 3), w = at('w', 3), e = at('e', 3), l = at('l', 1), half = { value: new THREE.Vector2(1, 1) }, size = { value: 7 };
  const m = new THREE.Mesh(g, new THREE.ShaderMaterial({ transparent: true, depthTest: false, depthWrite: false, side: THREE.DoubleSide, uniforms: { half2: half, size },
    vertexShader: `attribute vec3 o, w, e; attribute float l; uniform vec2 half2; uniform float size; varying float k, a;
      vec2 way(vec4 A, vec3 q){ vec4 B=projectionMatrix*viewMatrix*vec4(o+q*.3,1.); vec2 d=(B.xy/B.w-A.xy/A.w)*half2; float n=length(d); return n>1e-4?d/n:vec2(0.); }
      void main(){ vec4 A=projectionMatrix*viewMatrix*vec4(o,1.); vec2 d=way(A,w), f=way(A,e); if(dot(d,d)<.5) d=vec2(0.,1.); A.xy+=(vec2(d.y,-d.x)*position.x+d*position.y+f*.85)*size/half2*A.w; k=position.z; a=l; gl_Position=A; }`,
    fragmentShader: `varying float k, a; void main(){ gl_FragColor=vec4(mix(vec3(.05,.09,.13),vec3(1.,.78,.24),k),a*mix(.85,1.,k)); }` })); m.frustumCulled = false; m.renderOrder = 9; m.visible = false; scene.add(m); return { g, m, o, w, e, l, half, size };
})();
function lanes() {                                            // cold and warm pipes run side by side: their arrowheads move apart, so both directions can be read
  const L = TRACKS.filter(t => state[t.way][4]); for (const t of L) t.away = t.p.slice(1).map((q, i) => {
    const m = mul(add(q, t.p[i]), .5); let b = null, n = 1.4; for (const o of L) if (o.net !== t.net && o.floor === t.floor) for (let j = 0; j < o.p.length - 1; j++) { const u = add(o.p[j + 1], o.p[j], -1), l = Math.hypot(...u) || 1, x = Math.max(0, Math.min(l, dot(add(m, o.p[j], -1), mul(u, 1 / l)))), d = add(m, add(o.p[j], u, x / l), -1), r = Math.hypot(...d); if (r < n && r > .05) { n = r; b = mul(d, 1 / r); } }
    return b || [0, 0, 0]; });
}
function march() {
  const mpp = 2 * cam.d * Math.tan(camera.fov * D2R / 2) / H, k = Math.max(0, Math.min(1, (13 - .27 / mpp) / 5)); water.px.value = 2 * Math.tan(camera.fov * D2R / 2) / H; herd.m.visible = false; if (!trial || !picks.length || !k || mode === 'p') return;
  const gap = Math.max(1.5, 30 * 2 * home.d * Math.tan(camera.fov * D2R / 2) / H), up = Math.min(1, Math.max(0, (clock - since) / TURN)); let n = 0; herd.half.value.set(W / 2, H / 2); herd.size.value = Math.min(W, H) < 560 ? 6 : 7;
  for (const t of TRACKS) if (t.floor === level && state[t.way][4]) {
    if (!t.at) { let s = 0; t.at = t.p.map((q, i) => s += i ? Math.hypot(...add(q, t.p[i - 1], -1)) : 0); } const L = t.at[t.at.length - 1]; if (L < .8) continue; const c = Math.max(1, Math.round(L / gap)), step = L / c, back = state[t.way][2] < 0, f = clock * 1.9 / step % 1;
    for (let j = 0; j < c && n < HEADS; j++) { let s = (j + f) * step; if (back) s = L - s; let i = 1; while (i < t.at.length - 1 && t.at[i] < s) i++; const d = unit(add(t.p[i], t.p[i - 1], -1)), q = add(t.p[i - 1], d, s - t.at[i - 1]); herd.o.setXYZ(n, ...q); herd.w.setXYZ(n, ...(back ? mul(d, -1) : d)); herd.e.setXYZ(n, ...t.away[i - 1]); herd.l.setX(n++, k * up * Math.min(1, s / .5, (L - s) / .5)); }
  }
  herd.g.instanceCount = n; herd.m.visible = n > 0; herd.o.needsUpdate = herd.w.needsUpdate = herd.e.needsUpdate = herd.l.needsUpdate = true;
}

/* words, buttons and marks of the check */
const verdict = q('.nh-verdict'), chips = q('.nh-picks'), checkBtn = q('.nh-check'), openBtn = q('.nh-open');
const CUT = 'UTILITY', TRY = { c: [[['CH-WC-01', 'Stop chiller 01'], ['CHWP-WC-01A', 'Stop pump 01A'], ['IV-RF-1-CHWS-08', 'Close riser A'], ['CH-WC-02', 'Stop chiller 02']], [['IV-1F-1-CHWS-13', 'Close a ring valve'], ['IV-RF-1-CHWS-08', 'Close riser A'], ['CRAH-WC-DH1-01', 'Stop unit DH1-01'], ['CH-WC-01', 'Stop chiller 01']]],
  p: [[[CUT, 'Power cut'], ['MDB-WC-A', 'Switch off main board A'], ['USMDB-WC-ME-A', 'Switch off cooling board A']], [[CUT, 'Power cut'], ['MDB-WC-A', 'Switch off main board A'], ['UPS-WC-IT-A', 'Switch off UPS A'], ['USMDB-WC-ME-A', 'Switch off cooling board A']], [[CUT, 'Power cut'], ['GEN-WC-A', 'Stop generator A'], ['GEN-WC-B', 'Stop generator B']], [[CUT, 'Power cut'], ['TX-WC-A', 'Stop transformer A'], ['TX-WC-B', 'Stop transformer B']], [['FUT-WC-01A', 'Close fuel tank A'], ['FUT-WC-01B', 'Close fuel tank B']]] };
const did = t => /^IV-/.test(t) ? now.nc(t) ? 'opened' : 'closed' : /^(CH|CHWP|CRAH|GEN)-/.test(t) ? 'stopped' : /^(MDB|USMDB|GMDB|UPS|DB|TX)-/.test(t) ? 'off' : 'out';
function link() {                                             // what the link on the roof and the tanks do now, on their labels
  if (!linkPin) return; for (const p of pins) if (p.g.id.startsWith('TES')) p.n.querySelector('.st').textContent = amount(p.g.id)[0] ? 'charging' : 'waiting'; const v = amount('IV-RF-1-CHWS-07')[0] || -amount('IV-RF-1-CHWR-10')[0], shut = ['IV-RF-1-CHWS-07', 'IV-RF-2-CHWS-07', 'IV-RF-1-CHWR-10', 'IV-RF-2-CHWR-11'].some(t => !now.open(t)), b = linkPin.n.querySelector('b');
  b.className = 'say'; b.textContent = shut ? 'closed' : !v ? 'on standby' : v > 0 ? 'side A feeds side B' : 'side B feeds side A'; linkPin.n.style.setProperty('--c', shut ? '#ff7a6b' : v ? '#ffc24b' : '#c3d0da'); linkPin.n.setAttribute('aria-label', `Roof link, ${b.textContent}: show its valves`);
}
function tell() {
  root.classList.toggle('trial', trial); if (!ask) return; link(); verdict.hidden = chips.hidden = !trial; openBtn.hidden = !trial || !picks.length; openBtn.textContent = `${mode === 'p' ? 'Switch on' : 'Open all'} (${picks.length})`; checkBtn.textContent = trial ? 'Done' : 'Impact check';
  modes.forEach((b, i) => b.classList.toggle('hit', trial && !i && mode === 'p' && [...now.off].some(t => /^(CH|CHWP|CRAH|PU)-/.test(t) && !picks.includes(t))));      // a dot: the other picture changed too
  tabs.forEach((b, i) => b.classList.toggle('hit', trial && mode === 'c' && i !== level && i < 2 && (i ? Object.keys(now.q).some(t => /^IV-1F-\d-CHW[SR]/.test(t) && newWay(t)) : ['IV-RF-1-CHWS-07', 'IV-RF-1-CHWR-10', 'CHWP-WC-01B', 'CHWP-WC-02B'].some(newWay))));
  const racks = g => { const m = /^(DATA-HALL|TPR)-(\d)$/.exec(g.id), b = m && (m[1] === 'TPR' ? 'GUI-TPR' : 'BD-WC-DH') + m[2]; return b && now.off.has(b + '-A') && now.off.has(b + '-B'); };
  if (sldBtn && mode === 'p' && trial) sldBtn.href = '#power' + (picks.length === 1 && /^(MDB|USMDB|UPS|GMDB|DB|CH|CHWP|CRAH|PU|TX|GEN)-/.test(picks[0]) ? '-' + picks[0] : '');
  for (const p of pins) p.n.classList.toggle('dead', trial && picks.length > 0 && (mode === 'p' && /^(DATA-HALL|TPR)/.test(p.g.id) ? racks(p.g) : p.g.hall ? p.g.hall === 1 && !now.rooms['DH' + p.g.id.slice(-1)] : p.g.id.startsWith('CHWP') ? now.off.has(p.g.id + 'A') && now.off.has(p.g.id + 'B') : now.off.has(p.g.id)));
  if (!trial) return; const from = (v, t) => `${t} now crosses the roof from side ${v > 0 ? 'A to side B' : 'B to side A'}.`, S = amount('IV-RF-1-CHWS-07')[0], R = amount('IV-RF-1-CHWR-10')[0], ring = Object.keys(now.q).filter(t => /^IV-1F-\d-CHW[SR]/.test(t) && newWay(t)).length;
  const lines = picks.length ? [...(mode === 'p' ? [] : Math.abs(S) > .05 ? [from(S, 'Cold water')] : Math.abs(R) > .05 ? [from(R, 'Warm water')] : []), ...(mode === 'c' && ring > 8 ? ['In part of the ring under the floor it runs the other way.'] : []), ...now.lines].slice(0, W && W < 620 ? 2 : 3) : [mode === 'p' ? 'The cables then show who still has power. Tap a board or a machine, or try one of these.' : 'The arrows then show where the water goes. Tap a machine to see its valves, or try one of these.'];
  verdict.className = 'nh-verdict ' + (picks.length ? 'v' + now.level : ''); verdict.innerHTML = `<strong>${picks.length ? now.title : mode === 'p' ? 'Switch something off' : 'Close a valve or stop a machine'}</strong><span>${lines.join(' ')}</span>`;
  note.innerHTML = mode === 'p' ? '<i class="m"></i>in use <i class="w"></i>ready <i class="g"></i>no power<span>Simplified model, not live readings.</span>' : '<i></i>as usual <i class="a"></i>new direction <i class="g"></i>still<span>Simplified model, not live readings.</span>';
  const held = chips.contains(document.activeElement) && document.activeElement.dataset.t; chips.innerHTML = picks.map(t => t === CUT ? `<button type="button" class="on" data-t="${t}" aria-label="Power cut. Bring the power back">Power cut<i>✕</i></button>` : `<button type="button" class="on" data-t="${t}" aria-label="${t} is ${did(t)}. Put it back">${t} ${did(t)}<i>✕</i></button>`).join('') + (TRY[mode][level] || []).filter(([t]) => !picks.includes(t)).map(([t, n]) => `<button type="button" data-t="${t}">${n}</button>`).join(''); if (held) { const b = chips.querySelector(`[data-t="${held}"]`); if (b) b.focus({ preventScroll: true }); }
  while (marks.length) marks.pop().n.remove(); for (const t of picks) for (const g of GROUPS) if (!g.hall && g.id !== 'GAS-BAT-A' && g.id !== 'GAS-BAT-B') for (const s of g.spots) if (s.tag === t) { const n = document.createElement('span'); n.className = 'nh-x'; n.setAttribute('aria-hidden', 'true'); n.textContent = '✕'; labelBox.append(n); marks.push({ n, v: V(s.p), g, pin: pins.find(p => p.g.id === t) }); }
}
function mark() {                                             // open or closed, running or stopped, on the labels of the close-up
  for (const r of rows) {
    const t = r.tag, mine = picks.includes(t), hand = /^IV-/.test(t), nc = hand && now.nc(t), shut = hand && !now.open(t), off = !hand && now.off.has(t);
    const txt = hand ? shut ? nc ? 'normally closed' : 'closed' : nc ? 'opened' : 'open' : /^CHWP/.test(t) ? off ? 'stopped' : now.duty.includes(t) ? 'running' : 'standby' : /^CRAH/.test(t) ? off ? mine ? 'stopped' : 'no cold water' : 'running' : /^CH-/.test(t) ? off ? 'stopped' : 'running' : now.st && now.st[t] ? { on: 'has power', run: 'running', ready: 'ready', gen: 'on the generator', tie: 'fed from the other side', bypass: 'on the bypass', batt: 'on batteries', dead: 'no power', cut: 'switched off' }[now.st[t]] : off ? 'out of service' : 'in service';
    r.bad = shut && !nc || off || nc && !shut; r.n.classList.toggle('bad', r.bad); r.n.classList.toggle('rest', shut && nc); r.c.classList.toggle('bad', r.bad); r.nt.classList.toggle('bad', r.bad); r.n.setAttribute('aria-pressed', mine); r.n.querySelector('small').textContent = `${kindName(t)}, ${txt}`; if (r.num) r.n.firstChild.textContent = r.bad ? '✕' : r.num;
  }
  seenKey = '';
}
function reframe() {                                          // the words changed their size: the camera moves to the new place instead of jumping
  const was = { az: cam.az, el: cam.el, d: cam.d, t: cam.t.clone(), fade }, a = focus ? near : home, d0 = a.d, t0 = a.t.clone(); layout(); if (!touched && (intro < 1 || Math.abs(a.d - d0) > .15 || a.t.distanceTo(t0) > .1)) { from = was; glide = 1; intro = 1; sway = 0; }
}
function settle() { now = picks.length ? ask(picks) : usual; for (const h of halos) h.visible = trial && picks.length > 0; current(); stream(!playing); tell(); if (trial && focus) mark(); reframe(); last = 0; draw(); }
function act(t) { picks = picks.includes(t) ? picks.filter(k => k !== t) : [...picks, t]; settle(); }
function tryOut(on) { trial = on; picks = []; const keep = focus; now = usual; current(); stream(!playing); for (const h of halos) h.visible = false; dress(); if (keep) seenKey = ''; reframe(); last = 0; draw(); }
if (ask) { checkBtn.hidden = false; checkBtn.addEventListener('click', () => tryOut(!trial)); openBtn.addEventListener('click', () => { picks = []; settle(); }); chips.addEventListener('wheel', ev => { if (chips.scrollWidth > chips.clientWidth + 1) { chips.scrollLeft += ev.deltaX + ev.deltaY; ev.preventDefault(); } }, { passive: false }); chips.addEventListener('click', ev => { const b = ev.target.closest('[data-t]'); if (b) act(b.dataset.t); }); }

/* draw loop */
const btn = q('.nh-play'), setBtn = () => { btn.textContent = playing ? 'Pause' : 'Play'; };
let last = 0, slow = 0, seen = 0, queued = 0, ended = false, asleep = false;
function paint() { if (!level) spin(clock); water.s.value = clock - since; air.t.value = beat.value = clock; place(); if (level) walls(); march(); renderer.render(scene, camera); label(); }
function tick(now) {
  queued = 0; if (ended || asleep) return; const dt = last ? Math.min(.1, (now - last) / 1000) : 0; last = now;
  if (glide > 0) glide = Math.max(0, glide - dt / 2.2); if (swinging) levers(dt); const grey = trial ? 1 : 0; if (water.m.value !== grey) water.m.value = playing ? Math.max(0, Math.min(1, water.m.value + (grey ? dt : -dt) / .7)) : grey;
  if (playing) {
    clock += dt; if (glide <= 0 && !focus) { if (intro < 1) intro = Math.min(1, intro + dt / 5.2); else if (!touched) sway += dt; }
    if (++seen > 20 && dt) { slow = slow * .92 + dt * .08; if (seen > 60 && slow > .036 && ratio > 1) { ratio = Math.max(1, ratio * .8); seen = 0; slow = 0; renderer.setPixelRatio(ratio); renderer.setSize(W, H, false); } }
  }
  paint(); if (playing || glide > 0 || busy) queued = requestAnimationFrame(tick);
}
const draw = () => { if (!queued && !ended && !asleep) queued = requestAnimationFrame(tick); };
btn.addEventListener('click', () => { playing = !playing; last = 0; setBtn(); draw(); });
const again = () => { if (!ended && !asleep) { layout(); draw(); } }; addEventListener('resize', again);
const byId = id => { if (/^(CRAH|DATA-HALL)/.test(id)) openFloor(); else if (!options.power) return GROUPS.find(g => g.id === id) || null; else if (/^(MDB|USMDB|UPS|TPR|DB-WC-(CRIT|STG|L))/.test(id)) openFloor(); else if (/^(GEN|GMDB|FUT-WC-02|DB-WC-AUX)/.test(id)) openLevel(2); else if (/^(TX|FU-SP|FPCP|GAS-BAT)/.test(id)) openLevel(3); else if (/^FUT-WC-01/.test(id)) openLevel(4); return GROUPS.find(g => g.id === id) || null; };
const tabs = [...root.querySelectorAll('.nh-level button')], modes = [...root.querySelectorAll('.nh-mode button')], sldBtn = q('.nh-sld'); tabs.forEach((b, i) => b.addEventListener('click', () => go(null, false, i)));
if (options.power) { q('.nh-mode').hidden = false; modes.forEach((b, i) => b.addEventListener('click', () => { const md = i ? 'p' : 'c'; if (md !== mode) go(focus && (!focus.mode || focus.mode === md) ? focus : null, false, i || level < 2 ? level : 0, md); })); }
{ const [g, lv, md] = aim(options.start); focus = g; pose(lv, md); if (g || lv || md === 'p') intro = 1; }
setBtn(); stream(); levers(9); dress(); layout(); renderer.shadowMap.needsUpdate = true; q('.nh-msg').remove(); draw();
if (document.fonts) document.fonts.ready.then(again);

return {
  show: to => { const [g, lv, md] = aim(to); if (g !== focus || lv !== level || md !== mode) go(g, true, lv, md); },
  sleep: () => { asleep = true; cancelAnimationFrame(queued); queued = 0; },
  wake: () => { asleep = false; playing = true; setBtn(); last = 0; seen = 0; hot(null); layout(); draw(); },
  stop: () => {                                               // called when the visitor leaves the page
    ended = true; cancelAnimationFrame(queued); removeEventListener('resize', again);
    scene.traverse(o => { if (o.geometry) o.geometry.dispose(); }); arrowT.dispose(); dotT.dispose(); for (const k in mats) { if (mats[k].map) mats[k].map.dispose(); mats[k].dispose(); }
    renderer.dispose(); renderer.forceContextLoss();
  }
};
};
})();
