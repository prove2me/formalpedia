-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece421_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:46.801903+00:00
-- url     : https://prove2.me/submissions/3160faa4-7651-4d4b-a25f-336f115e4438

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
private theorem piece421_q852_oai : Chunk 15386024616 15456360368 :=
  certify 0x6003b60039e0042a003c253ccbdc01c570c85ff59a0400894007cc008dc008140091c0085c00964008a3ffe8bffe540029c00294002940028c002840027c0027c002740026c00264002640025c002540024c0024c002440023c00234002340022c002240021c0021c002140020c0020400204001fc001f4001ec001ec001e4001dc001d4001d4001cc001c4001bc001bc001b4001ac001a4001a40019c001940018c0018c001840017c00174001740016c001640015c0015c001540014c00144001440013c001340012c0012c001240011c00114001140010c00134000faa5c073282b8caf2779f34073d48efe432d530cbbfa68033531019ea0089753fc902732feee117ae52637d92054ebcc98e2f5fed570b240d9e3de20cd506ebaf78960572746f90e8ef30d299240800438001e8004f8001c7a954da43b77b458ec79602ddf70abcf7f39e13f02089bd65d8cbc5596f7f9a06b011f1c7e2c87f0666cb016602017aaf5d96ff65e5804498c1f6988ff3e5471c0c2150d887863071d6579606cfe6e31fe18414f69e4b01752bbd0d929d0ab36792014dbd9e0cfd6675665b240404964fcda6a9cb556d960451f85a95561858459ccb012b42e94db97b04c952a580f53cbd02c9440c7e40c9004a0ffa64ad123db56e38093778e89c8ef305cb0c0e886fff2253d5b5cd2280f948215f3beb73c89149035e5e90dffd67d9673a3801f4c24edc07ec7b8d71c0d72bed13b2ee1184ce8e036783dafefba52c13192409e7f6bda9c81ae4b0ce481baa30b8d1beee7610c502c80dfc71e6dabb0a6e381153924ba9d89ee2888c9020015e0006e00176000667efcbf20ba2f05c9618075672fc9154b6cc358e4d01bc1bcf5b6ee27cb7e26580bcc8329bd248331e53bcd01459e5cac5ca6921a2a89a0247499dfa603ee355cc701a1dc7a725e4028d6f8a03ca3df896581d09cce03340b422afc5041026f4b5e481e8c0381ab65f379c54c90357d888182c5a0d0f7638139f4a4039c5701b5d3c903988997a7a44a6a93c49200c0a655fb076b5caf40f7b0c364f87eacdc79248014eb0dbea7a3ac43b5c900c4cc575339c26ccf98a069244cf500ea098feec70027b7db78d41195c09b9205f60b1866d69cb365f47001ed27bd01749592ad8a02ea54b125ac4e46a90b240c6949e27f4f76746488e03b3112a0af99bdfee0d240017c24a650532394d860181750a80cf6799f50b2401c96e12c17b980ebb62804aac068eaa710dd37b1c0aa7456f4b484d69732280d4b0cc7e99550edb09c9012d29a8d06862fae678a002e5f0fa3747a5c254c700eda0ec4c7d5f5b7df807bf1338fc3df7044ab1c06f78bbf60812f622e78e00bc30a4221563b078b1408006180031800398001080004800018000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15386024616) (instOfNatNat (nat_lit 15386024616))) (@OfNat.ofNat Nat (nat_lit 15456360368) (instOfNatNat (nat_lit 15456360368))) (@OfNat.ofNat Nat (nat_lit 17494519995638388961098674449369573253066734593605724538160339162506664728244390839762743530215455607684894626794562467833233167341734237205369603493681853705360349364592887869035822630887099886712091845442875253306816067372875423644149844575836868575312101166098598028408589632863508313908459323471853284174873710390231589183798027483251794257426291494727023361868419641658444530318909501576652153648060644808651661295257891842088880931807552028502671959313027782180791237823777263907845444635758095907060135224574397112224788964281440074535909772295795342888662957679780716145447023783558515521027997831358272846072717782130732890324663040749489093867792218103143427377756068430646801108355552363754250219060994726735365626406625985566516748609080818302611633228540710431355469772768680571176833968815307768289904251983247192162521399809299497089914562724613748244482978141776027915871288653845063598154587671783417401081031877524516857937816143690009354121856940519276380560990889284833079687712108198784377878869083227382275621892463460578404529930046260268913084637902900436327873611585457634846660154604693801535533613608995149891578918102353264113637966405026274627273770080982664384301104894786131546152477953433552095838143025226770318660635845715459554592553697760287753211030246666318243746485518218335571395619982773102788154732968591916135306450089754815534710298017049196409125498602914461378286544257094399961286222174977122221993120524912074174162579176857753309976084529842215036964970047230370296422298187636941926087634408500812955937229196627122602781660145413973149002206509584438127716068097419639303671330861091832036387460201963375524286248250902949660341921796624948820240962493469043698216464271707954403135725149574030306975571535002753934595975572365077427249693863613590620818857181018362782576618567445766750864017502692199307173590882416284048838291641116184596319816672659943013504374272562244422945843113786255034655315069317571688286647539416861873864938697373828463267006523574752421726736800556729926469064106045459787102896300875451211787560187780931520514564037797967954394171876278609184909305198226302462907685236176468018078329824142569764949422909300348627422781891644627216743780670523274143424183238497348157019937420698947651119763250899423224317117462409498217251162638853674230322705676409916871221729078798224913932102651511123917971512466191097331254319890081068351491) (instOfNatNat (nat_lit 17494519995638388961098674449369573253066734593605724538160339162506664728244390839762743530215455607684894626794562467833233167341734237205369603493681853705360349364592887869035822630887099886712091845442875253306816067372875423644149844575836868575312101166098598028408589632863508313908459323471853284174873710390231589183798027483251794257426291494727023361868419641658444530318909501576652153648060644808651661295257891842088880931807552028502671959313027782180791237823777263907845444635758095907060135224574397112224788964281440074535909772295795342888662957679780716145447023783558515521027997831358272846072717782130732890324663040749489093867792218103143427377756068430646801108355552363754250219060994726735365626406625985566516748609080818302611633228540710431355469772768680571176833968815307768289904251983247192162521399809299497089914562724613748244482978141776027915871288653845063598154587671783417401081031877524516857937816143690009354121856940519276380560990889284833079687712108198784377878869083227382275621892463460578404529930046260268913084637902900436327873611585457634846660154604693801535533613608995149891578918102353264113637966405026274627273770080982664384301104894786131546152477953433552095838143025226770318660635845715459554592553697760287753211030246666318243746485518218335571395619982773102788154732968591916135306450089754815534710298017049196409125498602914461378286544257094399961286222174977122221993120524912074174162579176857753309976084529842215036964970047230370296422298187636941926087634408500812955937229196627122602781660145413973149002206509584438127716068097419639303671330861091832036387460201963375524286248250902949660341921796624948820240962493469043698216464271707954403135725149574030306975571535002753934595975572365077427249693863613590620818857181018362782576618567445766750864017502692199307173590882416284048838291641116184596319816672659943013504374272562244422945843113786255034655315069317571688286647539416861873864938697373828463267006523574752421726736800556729926469064106045459787102896300875451211787560187780931520514564037797967954394171876278609184909305198226302462907685236176468018078329824142569764949422909300348627422781891644627216743780670523274143424183238497348157019937420698947651119763250899423224317117462409498217251162638853674230322705676409916871221729078798224913932102651511123917971512466191097331254319890081068351491)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece421_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece421_q852_oai
