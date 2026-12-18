-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece243_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:24.153537+00:00
-- url     : https://prove2.me/submissions/c4b015c1-4b72-4459-80e8-53df1d495a33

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
private theorem piece243_q852_oai : Chunk 7567378960 7567951656 :=
  certify 0x1d97c7bf931c95edc806fb6f45cef788c344134f6590117779592ed70db71e0195aa517354688491c70275512d2f182d5a448201a1f6782fd89f0bd18df3403166120c88f166633c25df47bbca431ac501006fd105cda07377a01a96ce3de34121ce828dcf03a9b35977c2556383f5ccf4362b19fdee44d026e5f8ea796c92ab5f80026212c9da697beec02935f201cee3e9aaea3faa600d38c420c9de4b2dcb1cad5e1b1495d9de29206c576ae96b72ab85fe2a0cd826882a442e581015ad674dec7956950c021d3e5736a7263f8fb83aea81b95b497b48a10e38f8eca6cd424b5c58bccd09a0714a60a81c102c3526b9f56f38b78933878e0222a2ec4ae6a2db95020f67ba3f49e7d5b9e009c248912fe1d248f4017f0fd2a2c198033ef2017ae07004d0a038c367b6ecbef8ee155d4f80c25a3810d5335fd209ac15c12f3e9420279fe549603b7c3cbf8758ce43b00cd288507bf67770c7a5e6980444707699c485b4e0efe4712056f03005b23818d088b345a4a9d60cdfae646d857f4e38155093a8b025d566afc03a5c59ac2ed54bd466f16a601f9b2d4c54a0db2d490b195f7b8299ad418a0196c6517cc4a31d45de3d65e375f36a25f9e049c052aabfd9cad230402d0386c997656683e41983cb600c4185a23b3d48bbafc05be3d51f622c7a4ede2780e779eb34189cbb1185f564c9bfb086998605758356516a6aec575239d46065abdc6a6781e52e1994b91bf472591c0fff576272b3a89a8010510dca139b5a85a8d1bd503ffd5d89cacea269c8e24e8a9cd6c24b7b8724010b194af16f556194f01aa4a3532bf6b470076ee319cd493e010b5cc43709607bf030085ae621b84b03df805936a3deab84edbabeb26575d00e2336d590532e5a79e8d8a04f3eb347eca9ac5f3540c1e61293750f726db898644038f4da592af53340238630a8eed46046b2463b4207dba84101bf2e7f60b4938877cb04ba14f2717709cf540204f41e886477da6c759c60a9c74f62c5d13ea4a09e83e65a201c615394ac9b56588cccb007de8e28eb57038c082007b326b16c3668fe4387aa45b00a4f3c8c4432340179f1afbe70bb6e9141f37d508d7031a85f747c4f961b9407d7f7aa4a3fecf19af440270380d7cc0d66470849faaf217275f3c4900be578f6d4151eb6640a47c2797c9040c968359d5044049caffbec3a99e23eb9d100743f3e5c410b61912a1f2966cafcfb4e74a387c634919a066ccc546ca0de93d47a4b0261866c8dcb104dd868a068d1f32acee214f270403e0a927f3b6e15c9c1afd61ae805a970c1a80822e16fbe2d24c46d91d0daf595981bae065eaf9cac892bed3e2b5900468960dfb49452bfae065eaf9cac892bed36312c2054c18682809dcea8819f396e86b72a0cb337b485e9bd85f86451416881de6af51381aacbca60c8bec61c91c85649207dd880244d6a2b32d801eee197caaf3e281aeeb8fe6a8310b548a1a14d7d9e81aeeb8fe6a8310b548a1a14d7d9e81aeeb8fe6a00c3ae229eb131f02293d9e00a3a788e19a6c4146dab30c89cf6ed3388f34280ac70051d3c470cd35246496145e0006dfffff377fce2e13f73f588fa580d9035077bed2b1b69b92c02f9b9ff4603442b42de48101987512fc0419b4345024b734d0e5f64e13358a01e1af3237edea776b84702fa28e14371e3d0ce02380d627803c795f4c02a51c0b82c85927ea97052ca281158cf673d3c718a490c0a9e57667aa4a98da18605d8e297f69e7d5d95040800c1800568000380000800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7567378960) (instOfNatNat (nat_lit 7567378960))) (@OfNat.ofNat Nat (nat_lit 7567951656) (instOfNatNat (nat_lit 7567951656))) (@OfNat.ofNat Nat (nat_lit 994816752724493504319604729370747534023571895530248867086289983236567063541078826677507369037423143765632323698039893241153212973117976127232115129336410793415580894640197250231749439668811345813840226881922890817006690351964159887123665698774363068874304065384795713741916550404362981475609298997176092276961705430757035988002599362097175088020381231468272456688704619557648214858092767086101559352969430583703541428800257570384749500167745711039736094446727450487488960845053184719512734448489555817733229953041246348902739990830868245763016475159117078570768833644783144714940148561182769604956274371896984550120782587627133603629364047152294348777665959768208456890040743002671245715050253686692695314947100074561723789402443204287505258110797425814558920915206174871088591919815722516479054676384819267614156918290261384017777125031848433206113427277277190047482332227869459814048896440649759569009137291511242119244682534714882709855403488765760001282971209043585754546357294554623294148107053594354877453926048318311941422958329697478318285129330085641323790442559382387628916351941015462520608861242138189683427333689416489775868621492797239108938854064498644803505876421345593231673970993178553270335166233483508819910297397220961142761471470557299680611066108568684473189320227824426029775459568653857893766936857646915046813780463865527295801119474814884639722008968378111647288408839073358257343120077324760714767406293353655635247636860634332140486315739590533141334506322181589299317358141030877995851169556484336137960692435392120591130015395868962222823379445712348255800644982959126177671338811686932822085136448918637256922317427883395520345025042504926409752177459974595540888029932839818057093178920351093769695630563805841009683000223158797179676439362770876128176082078444153997701896161742218109297176735978336470380210678519577996386751462063838209926722710908185057904902275498876299575953117018956560802467006147812122542197850875425798529059912655508067566506701380039748366786825707843830667415029761857976764676127677922581303994464767254318460864892132762133816541854522844361887506224684638056123383518404478674510799821136879818354228840812902256620341264135176586401238565303467171575283850999713476322014768937532989476586525208545329065265282821142149256229511193664005868972124699388926793267734008941759246415454843755675986936366727578221721766301056650606610954706425483060070868627265662622071719772129094451882916143372945567025812437743511708126534018839923144633246590173558279801595479581310094658499004501473081362433174148490530680044124258852953842853684589929531533479046203164140212842273096002532762319016634970136147213712457568754643963980237314817364028957752307797659020451029394922818205288227143304062967419817928569619714528599988477814067353989790501272734183485690259668138147092300360959855669395806305309827136025136615756527549615193065486400948253192858166197748420229643164006362682362032913317213445026900763976113958614646672222315761377807992122419784757367751932600089662645657789037851644247516842725618483201) (instOfNatNat (nat_lit 994816752724493504319604729370747534023571895530248867086289983236567063541078826677507369037423143765632323698039893241153212973117976127232115129336410793415580894640197250231749439668811345813840226881922890817006690351964159887123665698774363068874304065384795713741916550404362981475609298997176092276961705430757035988002599362097175088020381231468272456688704619557648214858092767086101559352969430583703541428800257570384749500167745711039736094446727450487488960845053184719512734448489555817733229953041246348902739990830868245763016475159117078570768833644783144714940148561182769604956274371896984550120782587627133603629364047152294348777665959768208456890040743002671245715050253686692695314947100074561723789402443204287505258110797425814558920915206174871088591919815722516479054676384819267614156918290261384017777125031848433206113427277277190047482332227869459814048896440649759569009137291511242119244682534714882709855403488765760001282971209043585754546357294554623294148107053594354877453926048318311941422958329697478318285129330085641323790442559382387628916351941015462520608861242138189683427333689416489775868621492797239108938854064498644803505876421345593231673970993178553270335166233483508819910297397220961142761471470557299680611066108568684473189320227824426029775459568653857893766936857646915046813780463865527295801119474814884639722008968378111647288408839073358257343120077324760714767406293353655635247636860634332140486315739590533141334506322181589299317358141030877995851169556484336137960692435392120591130015395868962222823379445712348255800644982959126177671338811686932822085136448918637256922317427883395520345025042504926409752177459974595540888029932839818057093178920351093769695630563805841009683000223158797179676439362770876128176082078444153997701896161742218109297176735978336470380210678519577996386751462063838209926722710908185057904902275498876299575953117018956560802467006147812122542197850875425798529059912655508067566506701380039748366786825707843830667415029761857976764676127677922581303994464767254318460864892132762133816541854522844361887506224684638056123383518404478674510799821136879818354228840812902256620341264135176586401238565303467171575283850999713476322014768937532989476586525208545329065265282821142149256229511193664005868972124699388926793267734008941759246415454843755675986936366727578221721766301056650606610954706425483060070868627265662622071719772129094451882916143372945567025812437743511708126534018839923144633246590173558279801595479581310094658499004501473081362433174148490530680044124258852953842853684589929531533479046203164140212842273096002532762319016634970136147213712457568754643963980237314817364028957752307797659020451029394922818205288227143304062967419817928569619714528599988477814067353989790501272734183485690259668138147092300360959855669395806305309827136025136615756527549615193065486400948253192858166197748420229643164006362682362032913317213445026900763976113958614646672222315761377807992122419784757367751932600089662645657789037851644247516842725618483201)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece243_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece243_q852_oai
