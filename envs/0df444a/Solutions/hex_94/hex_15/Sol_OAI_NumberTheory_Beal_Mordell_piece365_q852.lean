-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece365_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:57.772315+00:00
-- url     : https://prove2.me/submissions/5c3f67e6-2cbb-4d74-b281-c69322e1d25a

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
private theorem piece365_q852_oai : Chunk 11618272860 11620056212 :=
  certify 0x22c9ff8c65b53ca98e132c030adb23bef4a9afe72525fae0002a0a319305e6d3ad977905cdc8cb86ba08e00d7c32e57fa29d980b04b022570ff85ce78197848f21e08a128613cc91c028faebbe01a895a80c0c0af8c91a403e05dca1ef429938489a82e430135cdecde90ad931d809b6eeb3ced12ffdf645006557e6a7ebaf40c67cc346b8040b69f081286558ebe46481155e657197e8d396019b97d202ebeace2f4009175d459f4c4da762d329ae07dcc5d11fe046cd3c1dac7b0541d163b88661a880d1f379fd47a8cd47cc8fcda73671b921818190ebda83d5d23900e1f40bcc3db7688cfd1bcaa01e8e85f8550d8c393e692517acb474de92280c762469c3da2cc145682aaef7f5dec1f80703a245de81d76c5cab38b85d011561ddca0c8b069f085a62cff910e06fe11403dd254f305055606ad4f3273b493d4edf84f0145f82b0ea7634fb7a01f19d63b6dcd311f3dc6c836406747b0bb4363ea6dd13a32ac4c336e19854c701d3db3493cd354a0c05060283014180a0c05060282dfb0cf759200c76fae0e3815c34c19f55149e73d00836bb4f3e093acc586ce8eb81943e4e798e0ab81c655ae02a4c6b00062806fe4924c420acba000920002067ecc3d11bf61b0a66e58067081d59661fe5a6f91c0c172fb2a0355c49265e48069e4c8bdddf6dd6c4b1c0302de0c0a903ded3938e02f1c40398e9e36a507724038857b8343db3ba31628084aa7171fa685c8fa4501b92797e6db249bb16181497af1767c442063f0c083da47a6a966ac58f8605e335a9dd2bcbf153c300b5cd292e9d0bba11e5d9a05ec8ac19ce14cc9c3f03b401bcd7af5431dd81e564ba6b638ea40bcc502bb62c59c409c3df7a033ec469202a7c2b9d2f24093d9e4479e14a0f5478e058320433b199f5dbb01f1741239834c5ae58201f89ce28a9f4d46a32b45d3021f117e5376e97371eeac8ae57f3b0af021eacbd61cfed6cbc65658028ffcc919b9d1fabc101f69f6b5de2a61172b8a0574112c77895d1dbb008a4c4520e9c254c064c9698083e0fec81c9f2cb69daca363ca06662c06996011b70eebd468f0243f006b4e2d28bb831522993ba206f493532aceeb3478adc2f59e6af813248e008199934e5f95b0b44300a483e71472094aaa8d7ca26d80c8f1440bd5f635b8fc24ce60a0df2d389036ae78040433cd6aec0b0d8c7aeb19b1859eefff12581d1a5c3e33a9af2b449061a12af8b597396006bdbf03743bdc39e43004ff799e6d1274a672f10beb81dd8f9df968acb0ec2396841b615a9cf8df45a2072141c107e0aace676e76763486056010d9a00db04184d5ab605444c7019e05b4b726c09390820545996ad0d33eab700d60d06e01ca9398ca1463aa032f5849f090b0b2d83b7b72220fa71e2965920002bd61eab56b301aca4753c3803ac03764814d3ce9306a4accbbc9b22aa6e2097a024536c63882380087800067216ddd6f6c1b23d7364813f83075f7650b884f11c072169f479ec9aa9222c9604da6284e1f1b388713524011949c7cb82161fc5d2480c807e061e1d61c03410222951803688704c75d65811129884e336fcf14891c03c3ee6b4f7684c3a2081aa1e5693569251b6b4503972ad917a4b1c1de08a037058183cd7f0171f247028aded4c37721da05f81486426f163caba7484500e235de0311394981a180d2e20d2350322628fc06b317790f3d19d3546280b694ea09c66c40c410c02b26606ce5a202f6ee496062ab69a3c322cd23b02385cd9f7161da4a382065c1d2b737dc6c90f408008580037800068000280003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11618272860) (instOfNatNat (nat_lit 11618272860))) (@OfNat.ofNat Nat (nat_lit 11620056212) (instOfNatNat (nat_lit 11620056212))) (@OfNat.ofNat Nat (nat_lit 1630037960094473437216494857497783559275448021609076448219676752491318195333259899151666441146608118929530522615875748266568489431188492376320398027032576816351374453949158516738828124554244586190482008745883806324085172301679144365591970213018652052860915074693149506286978473502508227361312062327389315505373733608743012882791009967454984191654410115722706977956019943943056204107480199874115644395732554539620395395698604057969995630703638630026259634437144427201195225003287878396491662762703628645406904382852652538947212695122609480614330315787104282762091269926520529052938775334228600215210712671826139131994345398756887460810863974049809784138120092205302844195647134380592732108878132333284968657485095894773091410088729995914820097733195526659594022485178633716356406329547666902083461361377847170966345129213110717458740585827926412239559322760595116867670072143248580157887357907944521515666301611946469490657574143081424809515942790478199153783340255322354097553743031636328900340537498172170126053022466370320484274731555108765967642761498172878826205026751284544181386436432199465036098568240547099303733092804548643416280862502408603329695731297812873951791764822438214219670275175077551897937178048222899559723202902628060386659322984022954786675945689049918341564473177417055232261029044788223747642278022027121313105661039708631283973829431973220958833095352993811901573933153953661142812526339583280276257224657778940520610597876668394855129852936614073451243837752278873601510805317312824716420704003341446315002309883858418146381677744226460152125108432842532191950663290418951093001601027084784361101489796069190652032350438359634601283680093033953617061874078868711993689109319795753901775887651817467202750495477869141724867717698738042995075999348527619104272313624292035253314643471454853415465476096356837548156790055459566683211804028015033029824295775016184137889945653846862907177660675486320993825331789552094463080770697459996464115071008485966177149378090348396017783781200877021080542257776617538956769721980947893418604071560371046459895309800175826322136052544748599191406535840133971392751804649888761321363146797383248526251240341696574354220489972325493779469754945337785669710447374527174371002218672635271869503107433209738973190882511639886468645992192012120038417813590812943526670235748578022793878364330612955109081832619891719705340412150992495706068427475078305593296741518948003343592975050353998351565261671732718521548245191142426214827776832906976497470431130831179880939837173033215658020957131813783341693208111608024007405760995641638430055308818493209062184945860821397157384691526896587965193857598922953477479017140002989126502423425756152957232308404459847122329437747193126464746530070208286697999554959058652909719347640220240446327088053433117342970891419374646500298805491111717946184444274534476918818879701761479403904986826483565936087009903877061585080480534464094807324695715917510455531787232324713178560095943928444070669080588241548206434013666529580747440964504239088419749887107100075158269662084578556409078694849326795210826418684106025871081474) (instOfNatNat (nat_lit 1630037960094473437216494857497783559275448021609076448219676752491318195333259899151666441146608118929530522615875748266568489431188492376320398027032576816351374453949158516738828124554244586190482008745883806324085172301679144365591970213018652052860915074693149506286978473502508227361312062327389315505373733608743012882791009967454984191654410115722706977956019943943056204107480199874115644395732554539620395395698604057969995630703638630026259634437144427201195225003287878396491662762703628645406904382852652538947212695122609480614330315787104282762091269926520529052938775334228600215210712671826139131994345398756887460810863974049809784138120092205302844195647134380592732108878132333284968657485095894773091410088729995914820097733195526659594022485178633716356406329547666902083461361377847170966345129213110717458740585827926412239559322760595116867670072143248580157887357907944521515666301611946469490657574143081424809515942790478199153783340255322354097553743031636328900340537498172170126053022466370320484274731555108765967642761498172878826205026751284544181386436432199465036098568240547099303733092804548643416280862502408603329695731297812873951791764822438214219670275175077551897937178048222899559723202902628060386659322984022954786675945689049918341564473177417055232261029044788223747642278022027121313105661039708631283973829431973220958833095352993811901573933153953661142812526339583280276257224657778940520610597876668394855129852936614073451243837752278873601510805317312824716420704003341446315002309883858418146381677744226460152125108432842532191950663290418951093001601027084784361101489796069190652032350438359634601283680093033953617061874078868711993689109319795753901775887651817467202750495477869141724867717698738042995075999348527619104272313624292035253314643471454853415465476096356837548156790055459566683211804028015033029824295775016184137889945653846862907177660675486320993825331789552094463080770697459996464115071008485966177149378090348396017783781200877021080542257776617538956769721980947893418604071560371046459895309800175826322136052544748599191406535840133971392751804649888761321363146797383248526251240341696574354220489972325493779469754945337785669710447374527174371002218672635271869503107433209738973190882511639886468645992192012120038417813590812943526670235748578022793878364330612955109081832619891719705340412150992495706068427475078305593296741518948003343592975050353998351565261671732718521548245191142426214827776832906976497470431130831179880939837173033215658020957131813783341693208111608024007405760995641638430055308818493209062184945860821397157384691526896587965193857598922953477479017140002989126502423425756152957232308404459847122329437747193126464746530070208286697999554959058652909719347640220240446327088053433117342970891419374646500298805491111717946184444274534476918818879701761479403904986826483565936087009903877061585080480534464094807324695715917510455531787232324713178560095943928444070669080588241548206434013666529580747440964504239088419749887107100075158269662084578556409078694849326795210826418684106025871081474)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece365_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece365_q852_oai
