-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece15_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:43.418696+00:00
-- url     : https://prove2.me/submissions/38bb60e2-e0a4-4b6e-8319-8d8032f728d1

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
private theorem piece15_q852_oai : Chunk 784 804 :=
  certify 0x70206040c08181030206040c08181030206040c08181030206040c08181030207e9c00000002425c5263a836016400000002425c5263a8366040c07bf83f0000008f532fdc6ed007c10000008f532fdc6ed1810301afe0fc0000023d4cbf71bb401f040000023d4cbf71bb46040c06391de00000543769ebac86e2200000543769ebac98103014ea1580000c260aa3dc257aa000030982a8f70e040c04b9bcff4b10002cfaa93864676990c02d3c000b3eaa4e1919db81036d400034b823d6892c00034b823d6b01e601dd1ccda18002f3a34dd0f682e3325e8002f3a34dd0f68c081b960035835ea91a800d60d7ab80c300ce040c08181030206040c08181030206040c08181030206040c08181036eba9730f093b2e3ce7b68bb8914568cf0f73b2e3ce7b68bbb020603ee4d60197bb3045b7a3b062a1b29fe6844f045b7a3b062ac08180d74bc6c193b6b14931e0652d0e4f9b15ac524c781970206030ca38c4c72fe8f184e035c73b392fe8f184e0c081809f28e3131cbfa3c61380d71cece4bfa3c613830206022cba30cd77986965c6ff94d173cca2261a5971bfe5c081addad6e07214b94894ab81c852f80bb00ce040c08181030206040c08181030206040c08181030206040c08181030206040c08181030a4748c8000bc498c8a455b0f5b8b738000bc498c8a455b3020603dc0482918005ae88680519cfedf5ba0016ba21a01467c08180e30120a460016ba21a014673fb7d6e8005ae88680519f0206033f04b9fb004f67a3c48640fb4605004f67a3c4864c08180b74fcd0c03b5c9ded78b032f403b5c9ded7b0206028d3f34300ed7277b5e2c0cbd00ed7277b5ec081808f9e9526ec09293bc5a9e5185ab645024a4ef16a7970207b0f2829c2dbac04f0d829c2dbac6033c03d818ad3216e66a20bc7e752ce16e66a20bd8103152c061febd53ab50187faf57015e019c08181030206040c08181030206040c08181030206040c081853a2b84deb65c1048239dd87ac5d47b21565c1048239dd9810301d631d7f17b2d68ebb0a04a738a03a13b5a3aec2812e040c05f8c75fc5ecb5a3aec28129ce280e84ed68ebb0a04b81030156f30391f3ead9029b0f7ae53710cfc6e0c1539029b0f7ae5376040d6f859e426cadd5c2907a62426cadd5cc07f807b0206040c08181030206040c08181030206040c08181030206040c0818103020641300000000eba2c47441cda6fb400000003ae8b11d10736e040c07d817800000034dafb390ab49fa20000000d36bece42ad3810301c73eb4000002a64429b3d340c14c000002a64429b3d346040c065cd0c00000a76b89dcdc832f400000a76b89dcdc98103016676e000040636ed7be62480001018dbb5efe040c04da67ebdf00043f8a95a3e74966050840010fe2a568f9d38103e3f0003164441db0704000c5911076f01e60207fffd7fff7800017ffff8000280000800017ffff (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 784) (instOfNatNat (nat_lit 784))) (@OfNat.ofNat Nat (nat_lit 804) (instOfNatNat (nat_lit 804))) (@OfNat.ofNat Nat (nat_lit 55318646909693891916755050829314298421067265355249572404448722780706576707114174440067671957172583113857373922194045348839021214008982953361426593038293002883788085102130387728142759748346573996730568027628618413746042946130179377267629911102038311612666865026224054353337954320958259335136835908835332163460911360244764174516967304354083185925218133808503920181480369604672776143854656269709902281490184220369295755939830917513227179986133682357984541450666364063236761896818198593236799906497265277190135772428094600690627571617070617090616093908595304058442087454064063842131663100993015857454195312921540406604005149290954159161482118653535276400497430054044692284960297048281570281860910020881341046298267751636411415379722052659266689097523962343397009192237824739587905739656942766898278747272329859359904554852089382490240708487091551636048147050129830378203863014919424647117916029709187896771402357848537469959108059086675466612583558000406542597109608043059561442623148562809050091701891629765929265074720863114487737727929538201721401654806950882406444942907526780992375235672338880073520790767120570742260296683966488444270860085975174682891036918567351103597758762947670869881734958682767839054244106994367364061021380405134400525036785458378803430813026213172321585304134208932042385207461675027478928503361633697630388169418709279614551862679228835400944456723685052969303099112731825336389345096948339903419685900928266755843402838508167167349133711984302654711748155401033889362330558122398831720583566784356865330213040061069602988863479525750758816900982231439860828064201045900127080062303332253512794135272025670805472342576197755907446225230433367272011244794776306643633997754898935809470845927597969931078376229695412926710681466848384111523027070421246061156772628952057204164653264194148633525521015777659365718919542252459366436632632574898262565474220507796968682729682825555551560039523441791577848256485566519142700986533472330185900121666596907564073545936884621765615432069926096197409726751251496693412836256149613279010182096272267179744724636776253094505408080113151261508164084769622202406328557821531769622860973092723789025341313658522889002537528683672438663202408732922526634224928178374717964212394286425931537864702971124344080768287470617595206916797277526048633809193438377874011903381554519870195769031955478027926269784760537513824517221981861836132202670057088093848302006447227663922688101302542189197412813120886365439552411687010489128853304205672364878029207784868718850950968093108031979519) (instOfNatNat (nat_lit 55318646909693891916755050829314298421067265355249572404448722780706576707114174440067671957172583113857373922194045348839021214008982953361426593038293002883788085102130387728142759748346573996730568027628618413746042946130179377267629911102038311612666865026224054353337954320958259335136835908835332163460911360244764174516967304354083185925218133808503920181480369604672776143854656269709902281490184220369295755939830917513227179986133682357984541450666364063236761896818198593236799906497265277190135772428094600690627571617070617090616093908595304058442087454064063842131663100993015857454195312921540406604005149290954159161482118653535276400497430054044692284960297048281570281860910020881341046298267751636411415379722052659266689097523962343397009192237824739587905739656942766898278747272329859359904554852089382490240708487091551636048147050129830378203863014919424647117916029709187896771402357848537469959108059086675466612583558000406542597109608043059561442623148562809050091701891629765929265074720863114487737727929538201721401654806950882406444942907526780992375235672338880073520790767120570742260296683966488444270860085975174682891036918567351103597758762947670869881734958682767839054244106994367364061021380405134400525036785458378803430813026213172321585304134208932042385207461675027478928503361633697630388169418709279614551862679228835400944456723685052969303099112731825336389345096948339903419685900928266755843402838508167167349133711984302654711748155401033889362330558122398831720583566784356865330213040061069602988863479525750758816900982231439860828064201045900127080062303332253512794135272025670805472342576197755907446225230433367272011244794776306643633997754898935809470845927597969931078376229695412926710681466848384111523027070421246061156772628952057204164653264194148633525521015777659365718919542252459366436632632574898262565474220507796968682729682825555551560039523441791577848256485566519142700986533472330185900121666596907564073545936884621765615432069926096197409726751251496693412836256149613279010182096272267179744724636776253094505408080113151261508164084769622202406328557821531769622860973092723789025341313658522889002537528683672438663202408732922526634224928178374717964212394286425931537864702971124344080768287470617595206916797277526048633809193438377874011903381554519870195769031955478027926269784760537513824517221981861836132202670057088093848302006447227663922688101302542189197412813120886365439552411687010489128853304205672364878029207784868718850950968093108031979519)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece15_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece15_q852_oai
