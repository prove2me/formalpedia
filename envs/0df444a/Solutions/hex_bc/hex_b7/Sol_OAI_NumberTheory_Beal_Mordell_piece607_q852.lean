-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece607_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:13.751938+00:00
-- url     : https://prove2.me/submissions/ef205998-3fa5-409c-a86b-57bc0f72be53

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
private theorem piece607_q852_oai : Chunk 30787500000 30804571996 :=
  certify 0x1d71e6703e01fc1bc5bf9604847257cc4777e3da4c7014a4e633f67bf5ce3f638068c0601f8130e400efc903a5acc2f45157b666d8a03228aa640f3228fad31405e5176d3dc5447fcce2806477d5f8518da52fc1033d56d32f34c3575098a04b170a2899aa19c46c300efe34cd1a86221298200cc787f8d8889149ce77340cf82b3387ca0b3077e011672a95be340fe006273401167e96b0b43c3d5e81590e4bee2114c8759c5031adfcb854c83ee5d8173224b5cf902adf9ef4900ff8ae4681af7895361818e9252202015b58bd01079a8b97e58625192238055b865673e435ca7c103fb97a60d804c620684d7f1b8d08fb303f798683fb2753c41f1f9a067104578e2bbe25730402b7f04acb8f8a773680612a802078c76bdb00c2dbbcef8beeb214dd57df999606d8ca28e043365f3f0404486d0e1031136b3760ceea8045912300f58c0edb9800257fff8800287fff6349cc9896461a344f14960548b214bcf3b0f7d2cf24024ee7b6318fb4e6d4e280610336441d933e3830c032acd81af693b10120806d35b28913aaa19a70c04bce4d961640195cf22960665bd35f3009397cf71cb027e126f9c6f7e95d3b8a02dbce2a881b692e2f40559bd9ab3f68bee86e2805f05f8783a1ca15fc10317a61d42498408a993e640ed36fb5894e81043c5ea451546e1c86adfb798e82e72ce7e3ae07623afa1306011ae3feed408acd1bd84b1486005f62e4ccc631584ab140800277fff4800267fff2531792102310249a7c19605fbe4f40a702b3ae05ccb004757a2561adddbacb63818f5eba03a2cefe5414c90300b87a67003805a9a79207c06dad0352fe52707140d73978ba1335b642986036ba167460bc25baf040dd6091a22042e71e2d19606101a65075e8262bb00668be0541d391be598a0045405a39d51a42bb008fd14d43826e93d3afe58066709b9320bb3101b2b4c986d1a361c9bd920137488753bef5195bf00cd8803e44316f4677519a01e37f80200993db83040800257fff0800257ffee34e58dd12a0c10d689ba681ed1cf68410912ff10c501e5ae4cbf89ce767b33e58065fe76608c9030670ec9020fa56350ed001f5382381acd7f8fa841c8d097ac902d5986f3a226bff46363812c9e67773fedf4dc09f73f8707e2f29c660808b0f3c7467a530c1b0c0c3c6b21e2481fb598e2808b4f45af1221863bd00ad2386c2156d1380c63806fd4334bad48c350252061692356608d31638019129193e4b00eb7ef3cd00a711b1c24d32a375f8117332191abb4e692fc01845215bc0e5993548601e87e93f0aed0a201c30053441de80f290b4b618070bb962c04da29903c5035001b2f86eb719e2e180fe3105718d27184efc0800247ffed800247ffeb7ffff7fff680006800048000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30787500000) (instOfNatNat (nat_lit 30787500000))) (@OfNat.ofNat Nat (nat_lit 30804571996) (instOfNatNat (nat_lit 30804571996))) (@OfNat.ofNat Nat (nat_lit 1373458702428674394271439134722113859940232902537908887823607110242838684456898657093883012712734234504384529164339590447881581620922805432078115353678701799673313180921470391481464728836527188511255190370719022444476282648092797027292289053059744097935723685447974987067337677239371911395121740088587489524514692904969288375745336433638462652934257430314639266645951899080453220392605405443904994887477208787789212462268649907357732643703955616473559248428461148125790302822987328535714300374116678714369009645674514058584708908370202876756025333434371440336790471054444663934842728304838332474924528099028863649607834226027535906079654529152022258747921727888363896703092126341178202759438475176489137336058946869684300354314054802002704648687972855278217501760129468573975774615345040904886570970124502382257029083291414901746198339063718660004672725444710839821687583031101285723185573181594749520607650375121465881186649493561760299486658444739146912316236335900857265543295972300084168653418579290802875722913952238618779373956263662902765409625605885784996788434234269159521794298765609235926422985574254982286747475676711613547756729398438701130147090271550147606985003883967588876928577370695195006307729719021142702374189460783467265075948811028877667788719718070190367047134955301064931593722945559982488930900764735413898278290037610882068035482957651151384623639284818108641009129995558103696138617542493531223650932393971621606438474699494802600702030590088586127482173024673935840544216941850226796455226966219445799891257595377831500156934188978123837238512422505372201121554325355838019642191874312938460469413812495136650257725320858830337076138106907403210156659730217761692682885807417109306917711762526563629476218024698589634762119750853622188309351719657291014195127731005841264211786875592345758304708698979572549325503446321012286087140497180242193292656853145957039108533474282876982537229937441006376782779249885726044394730843397562926594200304718885577308415679353882918840720256427664774510521550021205902311836142813668125441499062975666151342882205233213568643023984583842624226543955646257364988921688260744186770486460893228621775106256146121227122991959651636509745608526116274657242618590245321580264054305426020270080869531143918791889806307309758817331911289469871452343859310503832643233832267256199072777643457063066884649206229975218308410611075790805705719148433228444389081095) (instOfNatNat (nat_lit 1373458702428674394271439134722113859940232902537908887823607110242838684456898657093883012712734234504384529164339590447881581620922805432078115353678701799673313180921470391481464728836527188511255190370719022444476282648092797027292289053059744097935723685447974987067337677239371911395121740088587489524514692904969288375745336433638462652934257430314639266645951899080453220392605405443904994887477208787789212462268649907357732643703955616473559248428461148125790302822987328535714300374116678714369009645674514058584708908370202876756025333434371440336790471054444663934842728304838332474924528099028863649607834226027535906079654529152022258747921727888363896703092126341178202759438475176489137336058946869684300354314054802002704648687972855278217501760129468573975774615345040904886570970124502382257029083291414901746198339063718660004672725444710839821687583031101285723185573181594749520607650375121465881186649493561760299486658444739146912316236335900857265543295972300084168653418579290802875722913952238618779373956263662902765409625605885784996788434234269159521794298765609235926422985574254982286747475676711613547756729398438701130147090271550147606985003883967588876928577370695195006307729719021142702374189460783467265075948811028877667788719718070190367047134955301064931593722945559982488930900764735413898278290037610882068035482957651151384623639284818108641009129995558103696138617542493531223650932393971621606438474699494802600702030590088586127482173024673935840544216941850226796455226966219445799891257595377831500156934188978123837238512422505372201121554325355838019642191874312938460469413812495136650257725320858830337076138106907403210156659730217761692682885807417109306917711762526563629476218024698589634762119750853622188309351719657291014195127731005841264211786875592345758304708698979572549325503446321012286087140497180242193292656853145957039108533474282876982537229937441006376782779249885726044394730843397562926594200304718885577308415679353882918840720256427664774510521550021205902311836142813668125441499062975666151342882205233213568643023984583842624226543955646257364988921688260744186770486460893228621775106256146121227122991959651636509745608526116274657242618590245321580264054305426020270080869531143918791889806307309758817331911289469871452343859310503832643233832267256199072777643457063066884649206229975218308410611075790805705719148433228444389081095)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece607_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece607_q852_oai
