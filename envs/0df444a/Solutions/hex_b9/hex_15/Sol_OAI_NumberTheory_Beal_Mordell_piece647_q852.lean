-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece647_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:45.678379+00:00
-- url     : https://prove2.me/submissions/2cb6fa85-5c56-45b7-bd6e-b858d05a5d5d

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
import Theorems.hex_f1.hex_aa.Thm_OAI_NumberTheory_Beal_Mordell_Check_fast_eq_q852
import Theorems.hex_5d.hex_75.Thm_OAI_NumberTheory_Beal_Mordell_Check_sound_q852

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Certificate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certificate

Kernel-checked proof of the finite exclusion. Each large integer literal
below is a tape of witness data for a piece of the search. We rely on Lean
kernel reduction on naturals. Each piece certifies that the optimized
checker returned exactly 1 (success) on its interval and tape: this proof
of equality is just reflexivity.

The Python in the comment is for reproducibility of the data; **not**
used by Lean and **not** needed to trust the proof.

### How the data was found (explanation only)

The checker proofs don't depend on any of this. To find a witness for a
form, exponent, and line information (if applicable), the idea is:

* Look for a projective root of the cubic mod T (respecting the line
  mod 3 when supplied). Use Newton lifting. For a simple starting value,
  use coordinates adapted to the Hessian, which should have rank one
  mod |z|: take a basis v,w with H(v) a unit and w in the kernel.
  One can then expect F(v+xw) to look quite linear mod |z|. If 3 divides
  z, divide out a 3 and use the line for any ambiguity.
* Take the lattice of vectors aligned with the root mod T (mod T/3 if
  divisible by 3). We choose a short vector in the lattice in a suitable
  metric via binary lattice reduction, and take the primitive part.
  This is to trade off good archimedean behavior against large gcd of
  F with T (still giving a good lower bound on the determinant).
* For a radial witness, use the same positive metric as in Reduction.
  For angular witnesses targeting L < H(t) ≤ U, seek vectors near each
  real projective root r. Heuristic: write x = h(r,p), y = det(p,r).
  By the bracket and syzygy,

      H(p) = (x² − z y²) / H(r),
      F(p)² = y² (3 x² + z y²)² / H(r)³.

  Near r, dividing the left side of the angular test inequality by
  2 H(p)² gives approximately

      (T² x² + 9 U L² y²) / H(r).

  Thus a natural metric for the shortest-vector call. Limit the band
  width by trial and error, to have the checks pass.
-/

/-
Python 3.10+. Prints the section between BEGIN/END markers below.

from math import gcd, isqrt

TOP = 93750000000
DIRS = ((1,0), (0,1), (1,1), (1,-1))
BIAS = 2**19

def add(p, n, q):
    return p[0] + n*q[0], p[1] + n*q[1]

def det(p, q):
    return p[0]*q[1] - p[1]*q[0]

def dehom(p):
    x, y = p
    n = gcd(x, y) * (-1 if x < 0 else 1)
    return x//n, y//n

def gauss(p, q, dot):
    # Shorten q by p; repeat until reduced.
    a, b, c = dot(p,p), dot(p,q), dot(q,q)
    for _ in range(1000):
        if a > c:
            a, c, p, q = c, a, q, p
        if 2*abs(b) <= a:
            return p, q
        k = (2*b + a) // (2*a)
        q = add(q, -k, p)
        c += k*(k*a - 2*b)
        b -= k*a
    raise ValueError("reduction")

def lattice(Z, F, dot, T, line):
    # Find F(v + Xw) = 0 mod T. Adapt the basis to make this easy.
    v = next((1,y) for y in range(Z) if gcd(Z, dot((1,y), (1,y))) == 1)
    k = dot(v,(0,1))*pow(dot(v,v), -1, Z) % Z
    w = add((0,1), -k, v)
    g = gcd(Z,3)
    # Interpolate F(v + Xw)/g. Then linear start and Newton lift.
    a, d = F(v)//g, F(w)//g
    plus, minus = F(add(v,1,w))//g, F(add(v,-1,w))//g
    b, c = (plus-minus)//2 - d, (plus+minus)//2 - a
    s = Z//g
    x = -a*pow(b, -1, s) % s
    if line and s % 3:
        x = next(t for t in range(x,3*s,s) if det(add(v,t,w), line) % 3 == 0)
        s *= 3
    while s < T//g:
        # All prime factors now present.
        s = gcd(s*s, T//g)
        deriv = b + x*(2*c + x*3*d)
        x = (x - (a+x*(b+x*(c+x*d)))*pow(deriv, -1, s)) % s
    return add(v,x,w), add((0,0),s,w)

def roots(a,b,c,d,z):
    # Integer approximations to real roots used to aim witnesses.
    D = 2**180
    if a == 0:
        yield (1,0)
        if z < 0:
            v = isqrt((9*c*c - 12*b*d)*D*D)
            yield (-3*c*D-v, 6*b*D)
            yield (-3*c*D+v, 6*b*D)
        return
    extrema = []
    if z < 0:
        v = isqrt((b*b - a*c)*D*D)
        extrema = [(-b*D-v)//a, (-b*D+v)//a]
    stop = (2 + 3*b + 3*abs(c) + abs(d))*D
    b,c,d = 3*b*D, 3*c*D**2, d*D**3
    up = True
    for lo,hi in zip([-stop]+extrema, extrema+[stop]):
        while hi-lo > 1:
            x = (lo+hi)//2
            if (d+x*(c+x*(b+x*a)) >= 0) == up:
                hi = x
            else:
                lo = x
        yield (hi,D)
        up = not up

def solve(tape, z, roots, F, dot, m, T, line):
    Z, weight = abs(z), z + abs(z)

    def metric(r,s,t):
        return lambda p,q: s*dot(p,r)*dot(q,r) + t*det(p,r)*det(q,r)

    radial_metric = dot if z < 0 else metric(roots[0], 1, z)
    p,q = gauss(*lattice(Z, F, dot, T, line), radial_metric)

    def stats(v):
        f,h = F(v), dot(v,v)
        k = 1 if line and det(v,line) % 3 == 0 else 3
        n = gcd(T,f)
        return f,h, n//gcd(n, 3*(k*h)**m), h**3 + weight*f*f

    def emit(b, vectors):
        tape.append((7,b))
        for x,y in vectors:
            n = max(x.bit_length()-1, y.bit_length())
            tape.extend([(6,n), (n+1,x), (n+1,y + 2**n)])

    def band(L,U):
        vs = []
        for r in roots:
            t,_ = gauss(p,q, metric(r, T*T, 9*U*L*L))
            v = dehom(t)
            f,h,M,S = stats(v)
            if 2*(L*L*U*f*f + T*T*S) >= (M*L*h)**2:
                return
            vs.append(v)
        if z < 0:
            r,s,t = vs
            if dot(r,s)*dot(s,t)*dot(t,r) > 0:
                return
        return vs

    v = dehom(p)
    f,h,M,S = stats(v)
    b = next(i for i in range(64,-1,-1)
             if S*(2**(3*i) + weight*T*T) < (Z*M*M)**3)
    emit(b, [v])
    while b < 64:
        for i in range(64,b,-1):
            vs = band(2**b, 2**i)
            if vs:
                emit(i, vs)
                b = i
                break
        else:
            raise ValueError("band")

def leaf(a,b,c,d,tape):
    # Mirrors 'form', 'sieve'. If no tape, just for chunk cost.
    if (b*c-a*d) % 2:
        return 2
    A,B,C = b*b-a*c, (b*c-a*d)//2, c*c-b*d
    z = B*B-A*C
    Z = abs(z)
    cost = 4
    if Z<2 or 3*A*A > 4*Z or 27*a**4 > 256*Z or gcd(A,B,C) != 1:
        return cost

    def F(p):
        x,y = p
        return a*x**3 + 3*x*y*(b*x+c*y) + d*y**3

    def dot(p,q):
        (x,y),(u,v) = p,q
        return A*x*u + B*(x*v+y*u) + C*y*v

    aims = None
    for m in range(5,84):
        T = Z**m
        if T*T*Z > 2**167:
            break
        cost += 5
        if Z % 3:
            lines = [None] if any(F(v)%9 in (T%9, -T%9) for v in DIRS) else []
        else:
            lines = [v for v in DIRS if F(v)%9 == 0 and dot(v,v)%3]
        for r in lines:
            cost += 9 if T.bit_length() > 60 else 25
            if tape is not None:
                if aims is None:
                    aims = list(roots(a,b,c,d,z))
                solve(tape, z, aims, F, dot, m, T, r)
    return cost

def digit_info(pref):
    if not pref:
        return 3750000000, 25, lambda a: a
    if len(pref)==1:
        a, = pref
        return 150000000, (a or 14), lambda b: b-(a==0)
    if len(pref)==2:
        a,b = pref
        return 300000, (445 if a else 2*b), lambda c: 222-(b*b-a*c) if a else c
    a,b,c = pref
    bound = 37169 if a else min(37169, 204*b*b)
    A = b*b-a*c

    def digit(d):
        t = b*c-a*d
        if 2*b*A-a*t < 0:
            return -1
        return max(-1, 4*bound + t*t - 4*A*(c*c-b*d))

    return 1, 8*bound+1, digit

def scan(left, right, tape, pref=(), key=0):
    # Mirrors 'search'. Emit tape and yield cost events.
    if len(pref)==4:
        yield key, leaf(*pref,tape)
        return
    w,n,digit = digit_info(pref)

    def lower(k):
        x,y = -BIAS, BIAS-1
        while y-x > 1:
            m = (x+y)//2
            if digit(m) < k:
                x = m
            else:
                y = m
        return y

    yield key, 8
    i = lower(min(n, max(0,(left-key)//w)))-1
    j = lower(min(n, (right-key+w-1)//w))
    if tape is not None:
        tape.extend([(20,i+BIAS), (20,j+BIAS)])
    for x in range(i+1,j):
        yield from scan(left, right, tape, pref+(x,), key+w*digit(x))

def chunks():
    left = cost = 0
    for key,c in scan(0, TOP, None):
        if cost+c > 3000 and key > left:
            yield left,key
            left,cost = key,0
        cost += c
    yield left,TOP

def join(i,j,depth=0):
    if i+1 == j:
        return f"piece{i}"
    m = (i+j)//2
    sep = ("\n" + "  "*(depth+2)) if j-i > 4 else " "
    return "(Chunk.join" + sep + join(i,m,depth+1) + sep + join(m,j,depth+1) + ")"

def generate():
    for i,(left,right) in enumerate(chunks()):
        tape = []
        for _ in scan(left, right, tape):
            pass
        n = 1
        for b,x in reversed(tape):
            n = n*2**b + x
        print(f"private theorem piece{i} : Chunk {left} {right} :=\n"
              f"  certify {hex(n)} (by inline_nat_rfl)\n")
    print("public theorem exclusion : Exclusion :=")
    print("  Chunk.all\n  " + join(0,i+1))

generate()

-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

private theorem certify {l r : ℕ} (tape : ℕ) (h : Check.fast l r tape = 1) :
    Chunk l r := by
  rw [Check.fast_eq_q852] at h
  exact Check.sound_q852 ⟨tape, h.symm ▸ Nat.one_ne_zero⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem piece647_q852_oai : Chunk 34833079560 34854896232 :=
  certify 0x1b45d52a5aa8fac299b8e06024b73a441f627d7272401f403a6e423f64dc8000e646b3ebb0c1e8c1033e59280d03071f6c063808c707fa8bd45b100a5c61e054ff34c8d82760ab806559a7506eecc338ffaed0312f678603720231c1fea2f516c40a67e99225f340ed9f7a48075f243e59f4f2905894a34c0fc83a3e511b9a1a790004affff3bbf18b8d32b676ec70c0fae3777dc1745445d98e052b6329c1fffc3daf7140e79cbd96aed8cecede2807d32e7ab90720eeec01eaeb668c8ede7bc718e0053b49c1b679e83ef4011740a8b940a8895e810c91068fae7ee8abd00520d2d9c50aa83c5f81dfb0e1624490352b79c900580267ad641fda81f81b51550c96b0b0af1c100a0f35a8fb06076a00fe081352309def86c3022834b20364c88a9082011cb63f9b1935830f4017dd7532d7fd31150e7a681ab76a09286a0f338f45f788635ae6cd9807f99a78862673d7207871d50070ea9bb1e408e69ec00123fffb8919963f4de6d9102c30015092adfeec7f109b2380565461f787c293370f1c0d8efd025a2ec11998e2804c198d3ce0e7cbf29dc903d8702fce044d4dbc8201b981837a5585ea1c9c700b81c3862569967ae82005df18bd771018bbb0200089fffd4da8d0569470b6378ae3819818184b4cb2c28a2c5038f91095e528a9795f818ba36b57afd5171f8f1c010111625c3418d7c6081b23a06de7789c3dafc0e1cedb27956f74457e04c19020b78f60a94ad140e2749e3bfda25f926081caa4939ebb19e15bd039d6e0e731a4fbce52c19a04672d2d20ff45ce9a44703d9ea137ca7a77197a0129fadcf87f968dd5b24cf0085b65197f2fd969ffe14811018dffefdfac70082431a118cdc2646263819da25352878f3346d6ea6d458538f644c079e06467d235a222d03f1c38e06c99eea9540d31ae078398e3bb75fc00103fff96883b20e5815b1f7d46b3401b681b9aa28841a7b8603d8e8ae0fcf3ad5da4302236514b74a3d0ab2820031f0e259648f65a8874b026216d1ba8a932a7200be4fcf1b71bf1449bd2408001f7fff0dfa25d09db076df4b38e071bbd437a40a5814eed240174fc66558a273ac686480cb252ee3e3ac6a5bcc5033e89a84e294945868202443a75b6c62f7dc01c701a8778433499eb7249d658199067a6cc1e0453ca2ecd003c8ddd6edc7e007482005884253e7572480bf0200079fffbb43703b118a14d159a1804c2706d3d0c86d6fb472c03cf046b0bab43439f88e076a961b757ee71805ac7001f357cb231c97906820787867fb673c658c8c301c9342bb47c9c598068d132e32d68ed9441031d3de7aa15fc0680820147b41dc66e26a2e408001d7ffebcb3942884d232f940d596055af3eb51ec7ca41c447029d64fc7bd686f816bb92060e3c9c549f69b03f84700d309b2a1227239ddab920393b66e22644272ad97240d2ad203ea6d8320fe081c5e2f0af9248ce7750c0ea37b5ae804fcedc81922c3413a126d2b0d0c0ca657f29d620b0d858605d75dc72fd91b16e402331f26daab4d6047e072710cb002c5c75e9c3003ef5e8d894fdb15ff8a01bfd0e2300be102333140c15fea83d13f988100038fffd2dbee751d4cbb4fe09452c0636dd31b6be034b50860196f0f194d151e62f40ad0bc95dae79021c80eeb3c6fa6812c7bf30c08001c7ffe8800027fff880008800068000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34833079560) (instOfNatNat (nat_lit 34833079560))) (@OfNat.ofNat Nat (nat_lit 34854896232) (instOfNatNat (nat_lit 34854896232))) (@OfNat.ofNat Nat (nat_lit 1043391865505650631625293971978706889643863104461240688624776668499248943603692169891463178262671624212089490667251265984966619720914218830236302224689056663368619913997616230497370292082699043606996065849581262545648085550554159243718150041425250770127380071100359368999118767963721368386351712875000781253139472044445990572917232140176239490260043701974138708822661473155437966602008980054135337323950758684490651207758145096800785219204770909654448784880520507809303739013778363686633335901684767063543415150276386515697465873375407147838011836876807794746853040571054773611316319385476071670785694303236693490169545920105712340692050235984541216449555515170311419346784609132989886898627856385832771582944619079720911551950138866329279573375535127536619449558676839265742150268556438433829321701449469244676724095941425603408652536931100841256680916841393719236715791416359491170314719977605692674772255329029941323043512147691939316326770078637203085767903199033086749123762156358086686600461886033018397375463889997071775332857454753915409956314884692071015563844873929306693815166956148697343395458255961835957684050471538680863496547248540675502554364069566675130835528285982807390153188235476860519880337287833747747713194419969348363125582331738497505624764146246562073562157127049562663696210172788459968599544718208865138662454315770007611433074913646779906538830634302238780221399477228847997286864633170764563638188515752972120643956027042542846310840792721431672184823096768265691978375918686264226028493257752632671634806939288707248558053485310776852999248797268941376407771723993770492090691305474081615447241322228375081131114884833660349170686343976031868236842682159847252503443067388219961647692578331419794992644376669726918989870857339997002800247778293758373250932891959816023219190874902067481385132210916461686054974214171160172456574315830068573388381030189494184051552423676021549867510131904662168174888732317251617081267875318502385878367989179453850432158976894017864260674839869464270470748007110725992360966777363199691113049704313216540644219815423865868122012894012084908010074628696063697418115109771947066298617629687210832141231375303677735736193884312802475363035357211269200355897332968457434797502125459080972099455932031988849927676784753273939199998374667046395756198312562188429000124540120659290973894739177409976157026283069861845693488575014872574725608385843927626897725194011064595957519441197862093250112359623493793340858096419985710153599872870267483564580231549631730431749321146939096282831669399022551684584891238752146773461126125914662479959832728088749664151498007962128854607341766086576240760080040087808935482051504127426653956110167141485552259582297349500195008971251999565164598688417645936033284164491203807962035515237505838004277325864343050012812477119922571681466171825931576554337289759491940618317514588552713263579518548008963478395057138529992712) (instOfNatNat (nat_lit 1043391865505650631625293971978706889643863104461240688624776668499248943603692169891463178262671624212089490667251265984966619720914218830236302224689056663368619913997616230497370292082699043606996065849581262545648085550554159243718150041425250770127380071100359368999118767963721368386351712875000781253139472044445990572917232140176239490260043701974138708822661473155437966602008980054135337323950758684490651207758145096800785219204770909654448784880520507809303739013778363686633335901684767063543415150276386515697465873375407147838011836876807794746853040571054773611316319385476071670785694303236693490169545920105712340692050235984541216449555515170311419346784609132989886898627856385832771582944619079720911551950138866329279573375535127536619449558676839265742150268556438433829321701449469244676724095941425603408652536931100841256680916841393719236715791416359491170314719977605692674772255329029941323043512147691939316326770078637203085767903199033086749123762156358086686600461886033018397375463889997071775332857454753915409956314884692071015563844873929306693815166956148697343395458255961835957684050471538680863496547248540675502554364069566675130835528285982807390153188235476860519880337287833747747713194419969348363125582331738497505624764146246562073562157127049562663696210172788459968599544718208865138662454315770007611433074913646779906538830634302238780221399477228847997286864633170764563638188515752972120643956027042542846310840792721431672184823096768265691978375918686264226028493257752632671634806939288707248558053485310776852999248797268941376407771723993770492090691305474081615447241322228375081131114884833660349170686343976031868236842682159847252503443067388219961647692578331419794992644376669726918989870857339997002800247778293758373250932891959816023219190874902067481385132210916461686054974214171160172456574315830068573388381030189494184051552423676021549867510131904662168174888732317251617081267875318502385878367989179453850432158976894017864260674839869464270470748007110725992360966777363199691113049704313216540644219815423865868122012894012084908010074628696063697418115109771947066298617629687210832141231375303677735736193884312802475363035357211269200355897332968457434797502125459080972099455932031988849927676784753273939199998374667046395756198312562188429000124540120659290973894739177409976157026283069861845693488575014872574725608385843927626897725194011064595957519441197862093250112359623493793340858096419985710153599872870267483564580231549631730431749321146939096282831669399022551684584891238752146773461126125914662479959832728088749664151498007962128854607341766086576240760080040087808935482051504127426653956110167141485552259582297349500195008971251999565164598688417645936033284164491203807962035515237505838004277325864343050012812477119922571681466171825931576554337289759491940618317514588552713263579518548008963478395057138529992712)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece647_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece647_q852_oai
