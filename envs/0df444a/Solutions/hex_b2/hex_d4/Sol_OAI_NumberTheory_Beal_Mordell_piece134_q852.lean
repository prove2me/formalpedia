-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece134_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:23.771708+00:00
-- url     : https://prove2.me/submissions/d4f7f16d-06e6-42a1-b08c-9637d3226547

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
private theorem piece134_q852_oai : Chunk 3809681736 3809854764 :=
  certify 0x68dbdd68e7cef1f0a8a65816a40a7ebdccf9e6afc0b52bd51ab7aca6054dd79e0521a4c648eb1042529c701b896d88a6d2af7c4242266b8131a4d94709bc7594fbe6cd6d22946ee1dc7c5a2fa605213367645aaaee2aee4424c0dfc8fbbd629a05566f4817d209a19b4301c32c684732480cd85b9204282d8ac106c7536eda9b6a55179eef77c969204f37a133c3db932ca6e25ca1517b200661f9203e3b54ddc5f0bd52bf029a02b8e19967045920777aa7d150f4cbbf83e790804842d6dabb17f7515ecc7a43b26a813b271b2c1e30dfeebaa38b0e23dbaf8ca14de4ba688ca9b493790409ac776296b92179b0386fd71e4926813c89d19ca4be30ca866ac54268a218791a381747d40bdc82e5cdc09ed86d493c4a3e20de8e062e477f4817f282e40c3a079c7fc1f66e1ae8e03f9e19f98f780484f409cc373097743e9b912726baba584e93cb2effe0d266734204e7fb23c05c2e9605832a29a0d8744d38b5a0f8a0bcf95ad7ea28149ecc466eb4891e1c10289443072d9c3bbb6727329b5cb6713181cdd7fff9ce9ad95ce0a80b7e820e4fc99a06a4e423b86941b2ea2573f5e6bc08c3d9669204195cda9fac2fba53f027d59091914da6c1b82faeaafcc810224fb3c888d8aa7715e4aba4e716992f1492aa81632f11fb7155a4dbba5092f93bef89409d524818a5c2613b29ffe0bd026e4232e7ed1a0cc31ae6a32db3d415c51ffbe9354eda6fadc531c3cd962f45907cbe7818efb757b12574cdbb97c71a5e13c22119583e9e050c89f831a486551d5140995c2c2453d3bfd68870e88110cc176cb6f8607dc102ab3d3fd183409641a18145e4f9ffb46f53502c66df6e1e2197c8e58a04df59fa8fa3c88a73d140c201422e2d95309012280d53e051a994985b902b8bc5f19e40cd1cda8a051d371dd097ee51195343f575988974b77c8cafc103054b7c8f7f90b9cd8df80e6b55702293fbd7c865690279fca4a3dde264deca5e3c702cdcc636e96a116a05155f8dbfc024dd5f3470396e2ef3dcad4aa7204be68ea3d7bf2798cdd240f060783028e2d6a66660b7832ca381370057a71da14e856272c0a26d4fdd3e804ffbc8a4815fcc1e4fcd73b1cec0c2008e0dfdd9f7b5986068e83f67f025a048f40cf80a6ba5d9802fbe3a48146c6fa579e96875cfc0f39718a17b4e0c0d668e029714203c562fb64f40c1bf9e4c6b820b505ba48157383221999f303f4bc903f010c8f5c634bd5d8100a910b9edca1b3901e866eb0b5c3078760eb9a0592af4560f7996835194b03553f80249467855db6658177f2b477c8c46eccfc074dc9a074f14e6d8baa481d85a2a19d5a869cec0e2e933d7cbff8bb1f3196009ba586b2a51c3e8f4080ab444cd37f3ee96d1a68095ab11db6dbe2b7cfc09368da7dc7205b576abe681552d50a2f6fb12409654d020951561cfe656a7ad356780db60354d81dd69094102c279f44eac1ea45f8669a0450c917473d6db5e4583cf0373f482258d6c2811f810f933869cb5c050e50c0b0ef2a6ed074c53660811527874ec2ed4838d0c091cfce3e7c2899656081696a26c3ada0cff14103681f104a0889a2f18207980389775ea7633b02849b4ac3f5a0ac25e180c22f848b44900b8cfc0ec343422081992b360801f521bf46d4a73502a86231a0f2a8b6c3618168a8c79665bed033d018330afe79c2fe189f809e959abec736daf3d0255e1477ee63686bdd8a03ace38e0f0ddbcbf143024af8eabd498516f7a042ea1d34e7ed75b2d040ce56a4831ff414f498603db1e1d33b92b324f5140975130f63422855cfa2802291b638d24f613902f24edce4e3c0c5f6e180c1abc5164cefe68ef0c0369b3da63078cedc81d0d2366194c7d9dac103c5ebee2b931416368202f337e4b7fac84d5f4301d160651fe13bc0e7a0361261f71254297ebc302324140dbeec3159fe8a03d634db89949cc34bb1405c6edbc7f9c14d6e7e02f349089736dcc885c30091ff121d30e71913a181001d4fffff8b6ca40d19466c2a7ab2c0801c4801b17ffea7ffe7800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3809681736) (instOfNatNat (nat_lit 3809681736))) (@OfNat.ofNat Nat (nat_lit 3809854764) (instOfNatNat (nat_lit 3809854764))) (@OfNat.ofNat Nat (nat_lit 506423917738438133882784279283188498756796310173330861427084894690863730016656636716461045856581799289616174677591310540352698705882389543501769365916289087115472988366255932377508919368129967663498081675474563928082027017570320065628503071357074067900469029380310479751925847485378462588464087319432467102393581454818373754943160963508676392115249621714394460619447679142126920472142313612437854747410389415245490526652498362035279026167480896999960431723170686060249176895028942211074811441356006418364583502581581305194270803851894345378085829793672903073816181345621290388197193939684258276300914785939343552381403556922762889302078005214075324596601462422309680802293859434380988582111723822140138386828575037249662428526886069550471569594701654875787527068710756870192045951908253235913418217726450425202672020709423932746606382049582054773325055516617670905882745629722491600556514464454560044834653389407309008868259627931411482898449802308411925897560214116978481279316477483972693948175526805800591367890775185961226042887032646122158143861828741560247655304761593307453876584956408767933527257730202688717362549287123564765408513088297902846485728874068495651370015974627362123038714193248898992443612870910088479745535073978083245729702343338256377965402619728583557184692391016899017457791059942246366933355869556506968576406446038658438933321978560659673250750745565326904833987846091153459898971613121536419703408533986727953163893953692458616652816202924565797118953107400021964368314024086334404931389479319373835572401833440854149769510485792273078042933164047820250818854236661945654025915155010401906725820863461066788924894981769703415307053640156057055003604617938414501428125537144755334226933685078341723182587523650569233067717466279875203316874309783113013347304425941867283594052726159220674087361605094437918276573186240486608648928886319870142972834951763944089372145097586979874342971665384413560846440580837270537795544259450278169992112508665984488393050751971474432386325577339457149613230782269438139514332184040185716459150793933093524830739965139476923528070554054815761128312159197345317415416722058973227617638595018954160747513152449509386603467416372466747536797482036674513327078673805537825925628332395562318075811514764243167270429833822113734889725562015041853696071922735571268565406687156494929196139785321915113449549785492150187014038017054339364222988512735391784964309555186866107854939375063479079442650684523538180495931608746727256198793607894865517584240921596978498747078201263751208387197859335744232014023697718850275542830252889231811284761957702048705670136405058964920515507877690480874085060073423416613774749238312489981666093121998179734410503451339668400876186552456778962968024824106771448293887603807897313581443509872751670423514304970939425937237785679451385637249311279764066054164173651628097869323751062432774027721953292730061622479938943238315060720570357733059617187605955623430056902719543391656480388648876564870072188415214788449874387132829719784543223127706187883594646966961948997041138969566961557008318913313819276398719404072349468579491597210024060505989885275370703387517849078408306520484934830128407379827255638700864693971980531307669909769748488703939761613961481791961740032828903238035477200670175038105842706692272443500281994251611221932510782150013469825236148588723334918774818265865191810012770635879353425808969739912769348223778669673586011299193612872971446350483252858564490660041208382624101505775918509275022562019651039945439051776) (instOfNatNat (nat_lit 506423917738438133882784279283188498756796310173330861427084894690863730016656636716461045856581799289616174677591310540352698705882389543501769365916289087115472988366255932377508919368129967663498081675474563928082027017570320065628503071357074067900469029380310479751925847485378462588464087319432467102393581454818373754943160963508676392115249621714394460619447679142126920472142313612437854747410389415245490526652498362035279026167480896999960431723170686060249176895028942211074811441356006418364583502581581305194270803851894345378085829793672903073816181345621290388197193939684258276300914785939343552381403556922762889302078005214075324596601462422309680802293859434380988582111723822140138386828575037249662428526886069550471569594701654875787527068710756870192045951908253235913418217726450425202672020709423932746606382049582054773325055516617670905882745629722491600556514464454560044834653389407309008868259627931411482898449802308411925897560214116978481279316477483972693948175526805800591367890775185961226042887032646122158143861828741560247655304761593307453876584956408767933527257730202688717362549287123564765408513088297902846485728874068495651370015974627362123038714193248898992443612870910088479745535073978083245729702343338256377965402619728583557184692391016899017457791059942246366933355869556506968576406446038658438933321978560659673250750745565326904833987846091153459898971613121536419703408533986727953163893953692458616652816202924565797118953107400021964368314024086334404931389479319373835572401833440854149769510485792273078042933164047820250818854236661945654025915155010401906725820863461066788924894981769703415307053640156057055003604617938414501428125537144755334226933685078341723182587523650569233067717466279875203316874309783113013347304425941867283594052726159220674087361605094437918276573186240486608648928886319870142972834951763944089372145097586979874342971665384413560846440580837270537795544259450278169992112508665984488393050751971474432386325577339457149613230782269438139514332184040185716459150793933093524830739965139476923528070554054815761128312159197345317415416722058973227617638595018954160747513152449509386603467416372466747536797482036674513327078673805537825925628332395562318075811514764243167270429833822113734889725562015041853696071922735571268565406687156494929196139785321915113449549785492150187014038017054339364222988512735391784964309555186866107854939375063479079442650684523538180495931608746727256198793607894865517584240921596978498747078201263751208387197859335744232014023697718850275542830252889231811284761957702048705670136405058964920515507877690480874085060073423416613774749238312489981666093121998179734410503451339668400876186552456778962968024824106771448293887603807897313581443509872751670423514304970939425937237785679451385637249311279764066054164173651628097869323751062432774027721953292730061622479938943238315060720570357733059617187605955623430056902719543391656480388648876564870072188415214788449874387132829719784543223127706187883594646966961948997041138969566961557008318913313819276398719404072349468579491597210024060505989885275370703387517849078408306520484934830128407379827255638700864693971980531307669909769748488703939761613961481791961740032828903238035477200670175038105842706692272443500281994251611221932510782150013469825236148588723334918774818265865191810012770635879353425808969739912769348223778669673586011299193612872971446350483252858564490660041208382624101505775918509275022562019651039945439051776)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece134_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece134_q852_oai
