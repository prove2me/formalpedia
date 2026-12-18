-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece542_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:06.568624+00:00
-- url     : https://prove2.me/submissions/bfd8adf9-0167-4eff-8a48-0f154293f96f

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
private theorem piece542_q852_oai : Chunk 23327308040 23338088476 :=
  certify 0xc001140010c002c4000f3864f253bd094ffeeec7030be1322ff76ec9a9f3a5819d408c938a0caf22c7b2c0939263998ee6df299f99601efe3e578da5f8db3f1240582caceae72609a4a419602f6f801f2b75095bc6b2407eef579eaa2561ca0a99605847843bba4f9c24a1b2403ef9f1b8c5297e48a08048bde3958aeae014b0c03944db318cf870adb4248024343a43af342f07410041bd2db6f1de41f528a013206a0f18ffae25fd470157c0df41b90252c11e38066dd7d3ff8e1b1cec035b5a88dd93be2b27f8e00cb742eebd0f47efbf0002c5faf73e0c993c98a0602ffa5928060c3700d09a9647a638024c8201e7ba69e0c0d1fd6f4005d5f7e3903c97656080946b9e29ded86cf790c027eb6e585ddc05ec186078104304f3786f72f40f91aae15c526fb576041aabf51ad14c8e770409fd4b8f68fe00b0b7e07979d8cce68b8c02b05240821a34ed60ad0b65e802880b1500c343bfbd022cdd1d60d9b46ab907658021bd19711aac8e76fc02d11e70463713ee7606ea3ddf490d19db700e5bc29f9e05af38ffe381ca335bce4424ac2efc00337f10b2fca4ceb9d8e028301418090cc5e7a7e83d2e8f7b2c0319868decde35da1e80d4a22cdd4a80e4d6fc0800588001c80057800190da92ff956693a35e0807ff3830c09b93123dadcd00b8803c97d7bc13e46992067d9cc51332df8dda4c7002ea55c384af6e8e5cb9207f333f6774246b6abf026a554e4af51a62266180a02833f7a9706f0d79c900f9bae2d1336dd172031c8ab46b1a7fefaf4046abbb356c034f11dd8e026e294cc777072f6d4c701cc38c45f40bda591d8a0145e36b3b93f28f8b0401702403e83e61f443860220c5ef1154860fe85c70181816cfb3bbd3ba9028ad28596bf7db8d46180f68a81777ad36e0d30c07032ed44ab3bf54a38604cda7350aa437362f0403c6496b3163fc2af60801ce92065029529defc04558aa75b7a87e5c81d4d59f65aa31ebc6fc0d1e471ba676858b1ed8e05af77eedbb7d9ad400f7e6ef3d69cf6cc85e4805ab55eab1e13a6fbd00a59f413894491e0afe3807f413b4ea2b24d985bc90097360bcb3d7ae17204274bda6d51fdd18a79cb03146afaa88eb36b3df81caab9bf3367ba2aec01b3e21ca22b7cb60e78e03c7de52ec8d02fc2f4084682b3429293df0238e01578abb439abf8b700281111a853b3ce92ef9201321e386990611daf400d1165f0e74a87d8dd8e0159e1db74c095eb703b10faf35b64e96a00ab75840a2d12b30020b57358c85c7372014ea7539332ea1c839decf008dcef1a1899a26dd7f47aff03af83023abd00c6e59ce29ee7455d80a0c0506013b5e2f463741bade314015d5ac30a40b105c806e8be37bb95695ec0c5005a74137670da0fe861802f2a7b375765b3579e5450d90312edfa50faa1d97d000ab0002f000a900028f6a546aabdd80f3bd01480282332cb831db2ae580db4d74bdcc29eaa8e1b2c03e1f1b8fe42f8f077a28071cbca46e0d8bb81edc903b912b6b9b0672db5863804fac60ac5349d7b9964903937534a15e8b8d172181f1071de0eec1fd2130c0a97680abf8544c1efe2809380a71ad36be1189f1c063058b8818f2f236f18e0023eb8965a47b7ee30408005280038800118000980006800048000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23327308040) (instOfNatNat (nat_lit 23327308040))) (@OfNat.ofNat Nat (nat_lit 23338088476) (instOfNatNat (nat_lit 23338088476))) (@OfNat.ofNat Nat (nat_lit 17856224266425064204926147750486783890259739290031507714296327183432898343527305226307411469671539422959793855093189456264741056428570808072015734175969487230775815569971983116625570362752683164136867131846772427736410330778234832926230642543666157608635232867127392352567203485532382881532195758077551857950021803412274851215257009569553732239873062010889197791877499624104356699778963998689769454422624415816221492230686867909328560620753867835573517324534594113922861994388135538008710325136447494582404456549984871546811681117590800115367533185669750128547435254366409805787342009630109032038199186259536726809280350943339021237339690046658016653387099292827333004544435759993057260584954370047347480483779302110127463871125093128365104480396385544045815417287270121587236979040139945767529191369025408541485697495126924231344635311228024600848646111729201045630540163777735447975394694724009473202320832513424210932875324753481597534903790136826108334031698162554852986871772446129256823035883802288813653319415885104878019990981820878432840271130620243533642339782637676474463164128658829066436303327615662121368830396197367547815483868501271287157453158397854525395434627438559118807806893886275333602992210311522396505379185747049144262675406769793009603807503330296356753115399366301677941189868376801739281594169538944039011016169723498592363801438530557045786208463935670239117042367044066454715766350395351005859863613715445670216130732558805513223924890391974312023588780226863360784396220815284870208362893934574528996896339474165284982519112844244691264244346840943091676125858111507999482140870109946681951633917887104614344779434280364090107876028889271966070410878083668334339659540730355232708853032181695379186077017952232915822078421895742730706605914452938622599109536366890978614904415082303969664073883776095220975811501514077964726247134450148058847423282476301696151626100097383034048292894419627207141442331610081063294414570076475631181142718515075542831328954150334905818757738207244995335635814101810924102216617533865231002846269124089734767964427332007080519735629302742479936831499462217042297909228241341926620324275955107336839767041029810296842571474284853577845125987987527840088537307618847413450835960368449193401004358746724434595252956075076758579326495819494364967398536800963533524434830289297291504723702984709904016999269318324423381247145401098815510813679772102363869546377453348293810350068158055887749318502172229843903043066588056818435549678609730271577250180525098112051627698966903154466929084326591727272380382720138176250607144947091016568574096086900102609910653304248042728504492063395830564642308075737474324489089509877911165780938438404870923137541247689913133584084485037786180260371720321793188610445509346152070884664884449547758916302218523433821514103512498965615280351674239308936187360051205) (instOfNatNat (nat_lit 17856224266425064204926147750486783890259739290031507714296327183432898343527305226307411469671539422959793855093189456264741056428570808072015734175969487230775815569971983116625570362752683164136867131846772427736410330778234832926230642543666157608635232867127392352567203485532382881532195758077551857950021803412274851215257009569553732239873062010889197791877499624104356699778963998689769454422624415816221492230686867909328560620753867835573517324534594113922861994388135538008710325136447494582404456549984871546811681117590800115367533185669750128547435254366409805787342009630109032038199186259536726809280350943339021237339690046658016653387099292827333004544435759993057260584954370047347480483779302110127463871125093128365104480396385544045815417287270121587236979040139945767529191369025408541485697495126924231344635311228024600848646111729201045630540163777735447975394694724009473202320832513424210932875324753481597534903790136826108334031698162554852986871772446129256823035883802288813653319415885104878019990981820878432840271130620243533642339782637676474463164128658829066436303327615662121368830396197367547815483868501271287157453158397854525395434627438559118807806893886275333602992210311522396505379185747049144262675406769793009603807503330296356753115399366301677941189868376801739281594169538944039011016169723498592363801438530557045786208463935670239117042367044066454715766350395351005859863613715445670216130732558805513223924890391974312023588780226863360784396220815284870208362893934574528996896339474165284982519112844244691264244346840943091676125858111507999482140870109946681951633917887104614344779434280364090107876028889271966070410878083668334339659540730355232708853032181695379186077017952232915822078421895742730706605914452938622599109536366890978614904415082303969664073883776095220975811501514077964726247134450148058847423282476301696151626100097383034048292894419627207141442331610081063294414570076475631181142718515075542831328954150334905818757738207244995335635814101810924102216617533865231002846269124089734767964427332007080519735629302742479936831499462217042297909228241341926620324275955107336839767041029810296842571474284853577845125987987527840088537307618847413450835960368449193401004358746724434595252956075076758579326495819494364967398536800963533524434830289297291504723702984709904016999269318324423381247145401098815510813679772102363869546377453348293810350068158055887749318502172229843903043066588056818435549678609730271577250180525098112051627698966903154466929084326591727272380382720138176250607144947091016568574096086900102609910653304248042728504492063395830564642308075737474324489089509877911165780938438404870923137541247689913133584084485037786180260371720321793188610445509346152070884664884449547758916302218523433821514103512498965615280351674239308936187360051205)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece542_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece542_q852_oai
