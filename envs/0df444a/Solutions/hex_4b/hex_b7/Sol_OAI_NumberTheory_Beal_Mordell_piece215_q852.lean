-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece215_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:25.182823+00:00
-- url     : https://prove2.me/submissions/286dd9c1-8957-4590-b5ac-ec944e7c743e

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
private theorem piece215_q852_oai : Chunk 7551887872 7552867216 :=
  certify 0x33016b140be52ff40dd49026058aeb9303a5f82309200438d31a3160f6db391402e708d4b58537da6728e04000af7d0e1c2debb1d24000388d29e9a6e8e7038e04001fbffffe26cd02d3be11c555cfcb02fe92ceb238f9c5b62d658156614d9f9a8af2dbe15cd02438d7a36cd56be739679a0599d0ab3dea2bb18534702cfbc72c6c856b06e84e5815a3751b7ce453f0bfbb2c0c0c28ffa5046f201d5648124aefcb33cce5410f472c04e2c35f7e482dff06081142162829fbdd39c54c9038dc1a94f6d6675486a3815a4c2c4f754360f1e91c03b4439d59d9b68c5f62819a746a5363090ad8ac502932d43c8b1e1697d2c9204261b06a38ceeaff351406515b587fc512f28686056ee85a45db7f44a4b140cd98d42c57a687a96081404e40ece16419f5b4502470fdc0ac80a64c261812aed2ac1b5bd98644102e57f2f2b6554fd3182069eb28fe7e48a6e9905240a7b139d64fb8046e6081ea2c14e98866fae470c0ec48a13e91e27b87602fc9743251c387d1491d477640ad72fb373f352a39e7ed79f0616fe6320104980b55033a8be198ef897f71eb9e8e46a6d0cc3ee40a2e0d0cfa1d61adde806f6f3a18a3203039026d79ed1134ac7e2b8203b21dbe1efbe1e917212406d43b831aa52b58a7e050b8fd4193f74e0644eb340bbdd7e33fa1b29997e07294a1c17a724112f40a3193c9bf0920c93c6281a83089371870cb99c1021f02cf67be266b9de1807106a5920c462d6230c081ac1dfe97b868656e2815ae08fdafb39b6f6f0c0ee5d8cb9514521aca86053c3682a8dfd3931924702b25cffea73fbb4a10e3819dcb1b91fa6b79f65c501da949c0acf0843f2a8a062e40d5dbb2712a2b7c702cd9f31abc52f73b7618123c8c1e97a2498dc67c90271d9b5ebd544040782060c95ab54c18c4465b4701b7e9c941e993646cee380bcd6422db3520271591c0ba326dde7d77c37e718e04d76364807977f43099240a24060f2f49ef82b16648127146514ea5b2fbb7fc902a4d9cee298dd9846ef9205bf6579a8fbfa37e815240fcaf9d7011d91329af8e0639068daa718c0fd3d92407fa6710aa643d12f76e960496182d2f33689f9df94b0249fc0e33d9fabe1e0592066c8b711e1957b134fc7038d01914b35f8782c299206417dc18665855d3af52408a321cf7a668761bdc6960455c70afcb7020db3904b02d6d4cc29a36ae7c7fe381a3263c4fca67f5fe9f1c0b39e827cfa1f39776bf9606714176c970c04d241c7019fdc88427cc189c4f39200218e9d40ae0ec54c7c701e7183c61b6063c768c9200e37c8b48e5076a6771400c36c77f1c85adf46e28129a35c95f4c1b99e7eb2c05b29ca2f4eb7a1a4e9e4809beaa4445c0aee99c9c902003fdffffdb5f30c595e5a604d6ba5812f9f64749d76e9167f92c080106801007ffea7ffe6800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7551887872) (instOfNatNat (nat_lit 7551887872))) (@OfNat.ofNat Nat (nat_lit 7552867216) (instOfNatNat (nat_lit 7552867216))) (@OfNat.ofNat Nat (nat_lit 64141863045352639831304447933607221202087699383132322947408316678304590421858564377177027923425758392049843363799914713983853033088941712279294429604764204815583482962783527235651480230473507095064826680232178046381536401348367427807203532730428329566352116229626375623530097641730107029162988278835652310774796504199842269260317680376651051746572815427671873326179297384247197918049235236367733025903418383662537451394076293333889437464832637184141778052309826783359596788888887892950059666381380133934243332352149197526968929549669484440519002132657138635790483980010907017464419859411752344510737242786329573996420668861240362903499651218870004062648347261546195637964038479614213025775756509966043497418004884894218812011698335983881220229463617864623310552976774610867619026070676484281986061544451010718736747494037093416156379956297907691909620160181521118095518327157868998816651609084826294592704110064740095064582348222072348710212078326061488832016299921939338810407795934176002507017349307062903748595584125372470038778688645069712783024458956797215124928835371454330598403092890122558628805675109239325969249370875581098777245355196771604238123931442036232342012199581251042356498424419949002959095907902196444042854464975137220925257577754756120906731002416273195729542270898856079236718340531514201212888886748351616663611653794431410211465979839039495043981121516038045566949110771729992123917390234614814784619113413523016820478488724935191253418519260819256983707204397284706069402164889977421856482614217015232953718649272053978631089370207489154076290816051800486772770697025908252976749475838936037181589711307390519185863218876236548505942146939810111168146760702252959124054229041987865133302306610934745849656993012726866556811424208625351068039503460762746124275676809666913660081250446105934568808336641535012709235823575001017508802537351552349086284316243673890475869608706321946475285379206262873706357831954886479791525437298044447404722246349295300025826671352928052536327409731789121126993064150765122896130592084793860863428069057252354868904395296481882537037309394658683127818345559381238386848755170009740375078587807828217514708459826041982127911126933693857438221410542820930156304392937919630410397535107774526053317224500420270910357434595864924215247505202330543332226703254110166784208352666168913065054152744019632035736137194983015575803595853155142093083991554106447348853089116986503670384883346402445710260719071695731224137516282862370817) (instOfNatNat (nat_lit 64141863045352639831304447933607221202087699383132322947408316678304590421858564377177027923425758392049843363799914713983853033088941712279294429604764204815583482962783527235651480230473507095064826680232178046381536401348367427807203532730428329566352116229626375623530097641730107029162988278835652310774796504199842269260317680376651051746572815427671873326179297384247197918049235236367733025903418383662537451394076293333889437464832637184141778052309826783359596788888887892950059666381380133934243332352149197526968929549669484440519002132657138635790483980010907017464419859411752344510737242786329573996420668861240362903499651218870004062648347261546195637964038479614213025775756509966043497418004884894218812011698335983881220229463617864623310552976774610867619026070676484281986061544451010718736747494037093416156379956297907691909620160181521118095518327157868998816651609084826294592704110064740095064582348222072348710212078326061488832016299921939338810407795934176002507017349307062903748595584125372470038778688645069712783024458956797215124928835371454330598403092890122558628805675109239325969249370875581098777245355196771604238123931442036232342012199581251042356498424419949002959095907902196444042854464975137220925257577754756120906731002416273195729542270898856079236718340531514201212888886748351616663611653794431410211465979839039495043981121516038045566949110771729992123917390234614814784619113413523016820478488724935191253418519260819256983707204397284706069402164889977421856482614217015232953718649272053978631089370207489154076290816051800486772770697025908252976749475838936037181589711307390519185863218876236548505942146939810111168146760702252959124054229041987865133302306610934745849656993012726866556811424208625351068039503460762746124275676809666913660081250446105934568808336641535012709235823575001017508802537351552349086284316243673890475869608706321946475285379206262873706357831954886479791525437298044447404722246349295300025826671352928052536327409731789121126993064150765122896130592084793860863428069057252354868904395296481882537037309394658683127818345559381238386848755170009740375078587807828217514708459826041982127911126933693857438221410542820930156304392937919630410397535107774526053317224500420270910357434595864924215247505202330543332226703254110166784208352666168913065054152744019632035736137194983015575803595853155142093083991554106447348853089116986503670384883346402445710260719071695731224137516282862370817)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece215_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece215_q852_oai
