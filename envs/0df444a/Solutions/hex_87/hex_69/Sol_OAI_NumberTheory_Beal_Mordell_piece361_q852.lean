-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece361_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:53.283259+00:00
-- url     : https://prove2.me/submissions/f5ad1b13-8073-4356-80fa-e4532a023c6e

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
private theorem piece361_q852_oai : Chunk 11612055316 11613862701 :=
  certify 0x608d32a25b978fceaf63818ea97851330511cc771c08d308d12eda67e99886061f8f3c4816253603f013b0a46c9d06c791718a0684ca8ad83dddcd53040f4a33ef02926b9a804ba9dce72ee7b710e7d2c09d00fadfca07935bdcb9604b81bb354f63cee8bf01b30302dd3ebbfb77a01e1eab406f52f4a08f1400f35fed6df6efd57b05268132b52fa6cf9f884b90c041aa37f937b4d8818062d73ae2b68c6254503df509157ba7ba41d8095c51950f7aa572ecb98d10241bbef376ddb61bb1044de2f2ab6bf550403592fa9edfdd0758fa92f6a81ca1d57102ff934b8ffd83fd984f9b8c95858a06019684983ea7df33f010478593137c79e0f6792063fbaf15154352d3a315c24883a76f467f5716880bd97f8d4529b500970eb5e4a9bef5dc39600d9a16332b7cd3909430221687af94e4513dd807f985ec16eedca9f53acd0075ae49a71f0759709ce89fbad2429f308b6cd002397362145556272ad67e7ce4e3a3bc1001fec424d5507f1f2d8f55b4fdbbeb2c04f1e39f98bfa24717e066bbb985ab8c8fd181fdf66da35ed16685a31b4ca442736585d65c3c04bdd81ab18bc5e59003c50b82593a81571eeeef757e55c8bd20d00cbe0dd4890dd9722c41ce9ac3d4a6d21a2de8c7acd00c50191fa4775986173748511f0d1e4cac61d36853b23d46abf1b19d81956fdb75fb418b1403d9c54c5a14d4c0035bfffd04bcc02196c747a999d4b01bf81c70c5c6afcb697c9a00b07e31848539697bf02a41cb6837992ab1a6425811aa37f55de12ba121df2c055456786bc61bde7e48e07f0b9746fe2f353c8e4700f674d74d47f45ba5d59206c1da2b058525c95904700c456d67b0ef69cf1319200d020a838adb26afae47002e2c5242c0165f97c8a034b85ac29c63371e894700ce944d075b58b85a423815e1afd9533df02bafc0283e629ee0ea9e93b228055d48babab3a72e710c0ce97104e99fae3d02080e3419062e82d67bfc100607a5da61a3b9971f80cec23241fbd56b6fc102d49e42fbce61c4188202e49938362a3c3439040358d8cabb39a241f9de4803e199884ff8b0353d02741f517d9e947ff1e32580876e130e99481d8ec08a75a0c32c1fb3ac5b8e061f353086bb5ef37035af0097a2d7b7187a00fbd9c822f9ac93ef40fcc61ea6f47f456ef22806cf97baa991e8e8ec03b8d68281a78b543778e06ceac59cbc46007cc11403a97f9f3828ea46e0215c71aa7c1dadc4e6dfb95403a97f9f3828ea46dfdef87d05b2b02264e43010a9d44880a6c90ad80b63aa049cac94dd79489b6fa2c5dc43aaab81170f86580a23feeb61e2a2c30991610d9003a2833a9fbf8d97b5d5a7f62d8631f4e02490139845a913baa8d8efe87298135868bd2ed698cbcdf7423acc45874a2098e0381eb11c19775bb701330be40ecd720bf80bb9a0519cafac94556c37cedcd2149a03fa042080944abdec48ef835012e0b2e9ebc12fbe9e180744a5c1224dd079d49cd235c09d7140b69fb500175f503fea92747b240c07c7034bcbceaca6c9707202555628365eb3b1615243440b78647d6af7855a729619afed62aeb96cef9cd018878f6b81251a2ce02d7b5fe049768c4703cef9b63b38d8af87a029cde26b080637f51d4aa91640e91299b1056a986df23179f6f71da73c3b00c61c4afb636861b22a913f0fbbbb06827313409b34ffe584596df440ded27b3ca69c94b016a724f0a04c0f55d807da0e6522bb9b0799e22235c0cad14fab4175be9c7aa96b5152a9887bef725e510305a0f0433e1577492145971ad46bfcb41013c7d9a5b34955ea450543921107d2afc019d161967924e5083b659f23b94106fb93c02d1f198ba7b8b8f92081fbd64cdf45675fc1ac436547ec0e75a31117e9dece4be588ce369b369d2e6c777be94c0e034a8b2e631146dd6b98946e5b43b49b90015401d71f2e6206238931935c4923bef95ebe4300d7b4d735631565000f4ffff0c465b8c146ac8aa1e732c0980304d86a82d2c68f8e02c99b381761a786128324080078800637ffff7fffb80003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11612055316) (instOfNatNat (nat_lit 11612055316))) (@OfNat.ofNat Nat (nat_lit 11613862701) (instOfNatNat (nat_lit 11613862701))) (@OfNat.ofNat Nat (nat_lit 119373619633279214663815498898750768805214559266985748929448838277172241434385074275518276386596306183555141045233999394187902970338060629979572748114156658743724966178886452036570539458575755674022176099498118950445878689537704666609470986351917414935148067662239287033919659782748816684935842591355856095541451738759264760782563376952476319685824330950789668222996147424228579997238898172432404237002150007056947414711541171905889681920253412443563392273757173634081711209670190934746783470829062887867746188449402298534620313991182433268766020274065184851823742725099682686411904002826402973941619201599181241664531100726069209852860794821016683507808945580368587943326390097704082115140541298730629883066408559681976815636950693200694328664337677210417995891965899349687433535923011675216042908805567182375384719342764542275715521829400471971829571755587162034632911093885500433528536561580749555422381677478539411266309544575473756702123794297163664142709072921921338231729976734256375447655695158501671817681793111836041390448949151506538301894443181313568995084093454492829184139332110831753811429352401439898665843513024208495331753966546285769525237712256287275322835694744576726369752290571158015517195727627893109927241488291866846757684378022926249356199799469138479267927952059879478268314461184403066468767932362103867903790503375586824157574778316229895255802560858519661979464246539472124685900579107674704123314627040452255135601378594806803741064874525175715458288344365072353786781137196406624408511325843675176221079211207591267024660175059870436309510374884906033640209269672348785663414336389824278418440900024033818247612192516225245026472844089439820859813236552255550548951359660053295138162153931332243265943414700171782226680533420543011280369622996332037961853698906688209047263677369659445299851048512875364267600741265537285804929233250256000852108297654765100215447372707581918607493335965356278768212702002166728251015453697336858663272766619103287694206707164166578798409469472073001318820790569808687967451536553773444024331465114459369447399002805196007270803248501600093780323759120390112505091257169228964939032060174800056816439078705722988450239975368095058848142156073696528537069475705916784074865590204172235111121505127288188033914467209523925369675139757285572620798252074467280786168977879342414747590809092544956264725211718485976837536533475067069471134024496728037978983903738998826169816321429553520121068673339352354937368501093426281398623259318404261332431216520475952128551769599472017986101150085823167338049306150257074589049446863466178771393983791387399015794197010275806739687702158969311405126116774706673695307156303817442283202317146120901213541961098966912743060630395644046877216746772488648615980644231556267330220087818964161131937672237415508771175567683231203441539063307459881263827137494739050965112606622117221512581883534029300181498544179797832995934363325162594622672019972808044960551314674919154715391904932159875095626604270437855131439834759253730187364372962665225988766954628177709251029336621724358861900634651874819399161336356864754978680157864167757510264861407158500490838260218894770639097633984641370201728853402424327218015300591362896788665028184948234065142831781349442326264262637590966140593479953118568883371347975081130198196400313140090521426125252124807878198102574405252827784864839697175450846991817847153787601753242376420676571977833184269207241820072269157346064099596898145072109342266673379352848759678870521028257122204332461235109890) (instOfNatNat (nat_lit 119373619633279214663815498898750768805214559266985748929448838277172241434385074275518276386596306183555141045233999394187902970338060629979572748114156658743724966178886452036570539458575755674022176099498118950445878689537704666609470986351917414935148067662239287033919659782748816684935842591355856095541451738759264760782563376952476319685824330950789668222996147424228579997238898172432404237002150007056947414711541171905889681920253412443563392273757173634081711209670190934746783470829062887867746188449402298534620313991182433268766020274065184851823742725099682686411904002826402973941619201599181241664531100726069209852860794821016683507808945580368587943326390097704082115140541298730629883066408559681976815636950693200694328664337677210417995891965899349687433535923011675216042908805567182375384719342764542275715521829400471971829571755587162034632911093885500433528536561580749555422381677478539411266309544575473756702123794297163664142709072921921338231729976734256375447655695158501671817681793111836041390448949151506538301894443181313568995084093454492829184139332110831753811429352401439898665843513024208495331753966546285769525237712256287275322835694744576726369752290571158015517195727627893109927241488291866846757684378022926249356199799469138479267927952059879478268314461184403066468767932362103867903790503375586824157574778316229895255802560858519661979464246539472124685900579107674704123314627040452255135601378594806803741064874525175715458288344365072353786781137196406624408511325843675176221079211207591267024660175059870436309510374884906033640209269672348785663414336389824278418440900024033818247612192516225245026472844089439820859813236552255550548951359660053295138162153931332243265943414700171782226680533420543011280369622996332037961853698906688209047263677369659445299851048512875364267600741265537285804929233250256000852108297654765100215447372707581918607493335965356278768212702002166728251015453697336858663272766619103287694206707164166578798409469472073001318820790569808687967451536553773444024331465114459369447399002805196007270803248501600093780323759120390112505091257169228964939032060174800056816439078705722988450239975368095058848142156073696528537069475705916784074865590204172235111121505127288188033914467209523925369675139757285572620798252074467280786168977879342414747590809092544956264725211718485976837536533475067069471134024496728037978983903738998826169816321429553520121068673339352354937368501093426281398623259318404261332431216520475952128551769599472017986101150085823167338049306150257074589049446863466178771393983791387399015794197010275806739687702158969311405126116774706673695307156303817442283202317146120901213541961098966912743060630395644046877216746772488648615980644231556267330220087818964161131937672237415508771175567683231203441539063307459881263827137494739050965112606622117221512581883534029300181498544179797832995934363325162594622672019972808044960551314674919154715391904932159875095626604270437855131439834759253730187364372962665225988766954628177709251029336621724358861900634651874819399161336356864754978680157864167757510264861407158500490838260218894770639097633984641370201728853402424327218015300591362896788665028184948234065142831781349442326264262637590966140593479953118568883371347975081130198196400313140090521426125252124807878198102574405252827784864839697175450846991817847153787601753242376420676571977833184269207241820072269157346064099596898145072109342266673379352848759678870521028257122204332461235109890)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece361_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece361_q852_oai
