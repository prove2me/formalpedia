-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece864_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:55:15.777681+00:00
-- url     : https://prove2.me/submissions/42d2e239-eeb8-4ac6-a7f3-b8cd63dca3b0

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
private theorem piece864_q852_oai : Chunk 70084115568 71293943812 :=
  certify 0x300000ffffed7b2d07d392d86e379490200055ffffe00059ffffcf3c8958859000d830a3810002efffff65ca300f74ab0041945020005dfffff1338b59272b82ad370a58100030fffff00032fffffc301608040e2a539945020006dffffdffff5fffd200005ffffe000ea000c6000f2000b8b5f53df7b1c1d9ab22920016072903262d2ba13c701acc8e587981a2558820605721ae306fd963471402d8d2cf7dd2b6bfb7964816b3abf4ae684f47b70c08003b8002b8003a8002818b635c549779d8adc19600050a4a2d06ac9d27c30270083da1421d045098a02cc5d4246cf21bf85f1402a34718f544582840628044dcd4f84b8507aeeb1c02adfb2378a76e271b8604001cc0012c001bc00110ebb0f048f8449a2ea5cb02143e62ecbe78a5b80c3a504433ee41fe6de4901bd25c82c92adc4930d92016a4daef30be05951f324004b4570b5b51d1974864805a5d171fb49cfd82b0c0417370af31c291ef82280a05afaf58450131ec1007588a8fff4ed5e16a8a0112320106779a66ddc302000d600082000ca000752ead79125031b149d992015eed9232baf36f4fb140095e0ace6b6d9edc7b8e00850de4e82004ebaf4034aa1557d09b8bfc27648065517e6ed6003f12ef1c03a0834d0d1a2366365648189ec61f5a5157e72fc01a33f98351ce3749f628024790c7b22b1b08df0c0800308001a8002d80017d172726cbd666e1d367960180024e8fa1df496ccc701f96889dc4d04ac0378a0128592f9442d2d436c300bf932ba5b836dce818a00d7673ed88a60f5a331403fbe0004d5958909786006a1edb6d5826bb42c302000ae00052000a20004581806dff621c47235264cb1c0c77f2163c459ba566e2809dbf543dabb04ee5f4c9030f07b7b38a2c6ff65e3818698cd54a31509513cc9001555aabc525957c782013501db5115956f7fec7000c77b4b5ddb85981946977ebde62a3b9005edf7d1a9c4e9aa961803055fde48d2c9bb902000960003e0008a0003067c97b6326c799b819000c37a306da82bb5f2c029ac38021baf1141c9248056f5295c7d3c34c6fc02aa4c5ff584a77eaffe48045c01109c3274662b1c900245a9402c1242d8be8a008d8253f9b6c8dd4304700317126f3af56f3fb68a04000fc0004c000ec0003063e73099dc213d6277cb00a3e40096a3b648e2c06581a839d1d825671fd270c903d5a8c7c6813f67dd81bd8c40ad104f7442b0c037ddf143136b12b8e0811c62c0e95b7ebe2330c0cacff2ed928ff89e7860171b89c6a5a92baf1b140437ece3da7ae30dcf8604000d40001c000bc00000625d2fe079bce13fc54b026563c5859005bdc9dd9201d9de2bafe676d61de1cb03b58ce72cc44c4b155f9206b2ec113844f3a69fe9240611edaf2b2e426c17e065bafe8c9ca647def40800158000d8001d8000980012800108001480011 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 70084115568) (instOfNatNat (nat_lit 70084115568))) (@OfNat.ofNat Nat (nat_lit 71293943812) (instOfNatNat (nat_lit 71293943812))) (@OfNat.ofNat Nat (nat_lit 965796388937032929033708778931031940689797608054203696927090423437431568043257939516820579115401274726015973392216864647724424968684448364035869880189162015088894729322368130489427024378717930809499520902357153273118904897286164702147192697371290407619403688931947950130966032115821274070502336433972687719376440170429511583147127350455629543709844291763250516231191967171351281270548505575914038609259379672563481015335902746228349363055586290774360342435666948221906660160649002339849019476483328907372759051386180764908611069262692589063244867239032363274944722262033688778703759688215113857464354100653306406348931398453553952931333813004502435401184977692769098598183239264655574804981918550022749201269143589288614038178042997256351090831910799767683528599805109190532919792317398711315149223970437677886125036842748687011846347451661250854924483953863136607706322997973632170928005221576803250073969466849064109225662788006718105821565194027209160661618731104897324757022315340070207245644567503241567323905114062404749299344704588965072823424290541409481625565457519230292822659430681006622830004549914612666447162744526867401379492163708507913266366069765970619367947824163541233546782365372302173849169156378562406111628239059885306505537318108345424378631918528539300793056124988162960375994584159660437849593863828705626912832160659633282687762661520074434740793848701868765334997036161386676225764699216161837219569442728248209292373830071492587110901006408082276647569457487764947870194791889888949193321267832335607605522330384205012370795055996204250666221392344638324911722443026895047756286382871527734204004101499685065789068511031941925537695994353781715947561877957760815992851515358245320706631197376134772631753869855704767843301044107052062952634634658121494627445267455390692930389589495462506514760029898247343591668520077417010020062054614664399139069241992721285726052861775825378127363995330050096373127306500819517814028118547307136638999967625042082639122223354854683655587616256282767264242349648391836258799945413828769592478131880909535232255833040287774523548448642098313438977266603776197023355203349784636384297814998561132445977329021751454575735770902045988188220137360207032645977913231659177849476375343486931387343134914362015427769302243566427718208696032679551713110416692405181930974329627729027011994788421767296386949373335914629254636126570641990463669130580183947183061409729480614298918415970504918484309955510424057341068866862287683601) (instOfNatNat (nat_lit 965796388937032929033708778931031940689797608054203696927090423437431568043257939516820579115401274726015973392216864647724424968684448364035869880189162015088894729322368130489427024378717930809499520902357153273118904897286164702147192697371290407619403688931947950130966032115821274070502336433972687719376440170429511583147127350455629543709844291763250516231191967171351281270548505575914038609259379672563481015335902746228349363055586290774360342435666948221906660160649002339849019476483328907372759051386180764908611069262692589063244867239032363274944722262033688778703759688215113857464354100653306406348931398453553952931333813004502435401184977692769098598183239264655574804981918550022749201269143589288614038178042997256351090831910799767683528599805109190532919792317398711315149223970437677886125036842748687011846347451661250854924483953863136607706322997973632170928005221576803250073969466849064109225662788006718105821565194027209160661618731104897324757022315340070207245644567503241567323905114062404749299344704588965072823424290541409481625565457519230292822659430681006622830004549914612666447162744526867401379492163708507913266366069765970619367947824163541233546782365372302173849169156378562406111628239059885306505537318108345424378631918528539300793056124988162960375994584159660437849593863828705626912832160659633282687762661520074434740793848701868765334997036161386676225764699216161837219569442728248209292373830071492587110901006408082276647569457487764947870194791889888949193321267832335607605522330384205012370795055996204250666221392344638324911722443026895047756286382871527734204004101499685065789068511031941925537695994353781715947561877957760815992851515358245320706631197376134772631753869855704767843301044107052062952634634658121494627445267455390692930389589495462506514760029898247343591668520077417010020062054614664399139069241992721285726052861775825378127363995330050096373127306500819517814028118547307136638999967625042082639122223354854683655587616256282767264242349648391836258799945413828769592478131880909535232255833040287774523548448642098313438977266603776197023355203349784636384297814998561132445977329021751454575735770902045988188220137360207032645977913231659177849476375343486931387343134914362015427769302243566427718208696032679551713110416692405181930974329627729027011994788421767296386949373335914629254636126570641990463669130580183947183061409729480614298918415970504918484309955510424057341068866862287683601)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece864_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece864_q852_oai
