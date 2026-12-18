-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece653_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:52.419746+00:00
-- url     : https://prove2.me/submissions/cd41c0f4-5535-4eba-86b4-d35cb303eb0e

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
private theorem piece653_q852_oai : Chunk 35016503328 35035384712 :=
  certify 0xa821eaa4e35835311040d5771922593a827de80f2a933fa7dba247bd005791dcb713c4460e58a016138b8dbbf5f7f7197da954004ac36f0b08135dc7ebe2a6eab47934536f0c08002a8001865c045faa7da5d2db8607079fded860125d35652409ba3b46a7aafef8a7f8e01feb0c0cd3d67653cd1406074de395af3eeca968e0404ec13f4a62cdd3b01f508431c6b06e8abfe381481b937e6765c21bd45007cb4618d22d66b9878a00babc131ee4c98b1d040317e301e8abb0da798601033de2096c07a1f3f0153175d1efc66d8a59c9201aa8411a7e43978ef405a9b8d1baecacbeaae6481d017c6730df8023902137ca6f67c8596a000305c6539652568f40345c591e48129b6232a481581ab9ed69ecd3500a9308572fe6470c09638056bc4428582c065bd00b92483e53205dd47a1804df4bf410aba09c3e29fd4c08dd2c3dfbf52987c0f42a5419349eb2f70c037459b6b716dd6c19db29e010e803c632621df7943020010200059d03d32d9521cbcc382015b2808e05ba1f4d92f2401d646d4905bae7ffe0806527243b45debdfec1008f598475b7456e77a077acc11967116cd644300b9f9530645bb53efe1817d645241d0197cd2c100ccfb6068d2ee3e9f3a7f55b2069409c08cb37b42e3e0d6676ec3658f16e003f9e6aefe76477cb6bb45301187ed2b7729b0d71f6aac43b9c4e7a2c58f1404295ef56e6b3fe5b48601a8164fbcdb30b7b21c0e4d700ecf2ff17e811d9790007d000267db8874d4d99703a00f2c08d2ae517dd46f62285a480402911ca260bc194fc02b55d8070e6db09908a480641547099829a496b3490078d6cf119e173d67d8a07b8f6da086ccfcf85c303a7cd252731c274368201a6478df659f21e6b040ba81e53f827a48ed7e07926acdbba19c4aaf402744f88894a4be5e7fe9606699d72c4b5f044e40642562b3e7efb0f6e8601b32314eab4c2cbd343012625c163f438e9bdce3807ec08641220c6463c1009ba0869e7df5a5e3d01e78058784edfb6ad9b4e6000f200043c688c2a1b2d96cef88a0076a092b0cb8f119481240015130bedfed936bf628069d195a9c281c7ced4503a26b402f5f4a0f5d81a402b075353fb742f0c027926f498326569d7e0280e72614f6eec4d86c701167ed35e9f9b67dd80545de4d2f0f33e5c70c03bd56940f074bae21a28069d552875b987540a5b2c0c333c7234b380da75000730001c61ab4403a9006ef77d1c0b09891bd9e237a66b2a480c17663343dd27c15451c091d285308df451a2f58e066bec0670d4d7238bf01f55033b19f16b22da180687f156ff7e1abd2794903787fb14005205d996e3805d40a6bcc21d2fbdc100f2abc4668b1666de8203d5a3b7b7437f34dbf03669eccb9647535ac6a9200daccae126e832c14ad4b008601a81c55a2c3dc7a38059b22c905ed6bc03bd9a14a55a7666010f551d900e84cd40d38d52ccee7e09a41d6481902612ef495792abd036e56b08247138a8e82068060ba4eab593300d967ada35a635b91f8a017195ae5cc3254a53cbdd87640166f029c60cc695c7ec1cc48da7693da3900bd5ca8397217d1b7f765804d74358d04a4ecc04aea861c71baa57a5a280404505d68c771539009f806ae998a0e96804a5806aaba5ab91ed30d2000de0002cf3df9af6d96e92806c49a001256740f103b157a1140408ff2f2fca3c266438e00b93d29df39622f97c30362f03ab29815d217a018d0a4bffe1e241edcc7340bcbe164bb8c0316e06c15ffa9d55e1326c37240303bd6a4f69fb06e5d096064bfd612a81f929bd86cb0089eba63c8163835df807fb630069f60c8d0fc0146672271d7256127e01922822b78518464572a6d30087ac37c04ee7169d190e1eeced518d94bc434d303f0b2025bad7b61e19279afb1b2304307bc87440cda7fe028ffbd5a7500069000114f7d65fb4a07c1c6fc02c0ce9eee2b83b882860776736ac353ae4bf78c700af0e7d3fe84e33fdda381b0c831362d2b7d56fc016ba6e584502eee4e0806a88620a9faebf9d10c0e18fcc125dc688ade86063a1b769415634b4ff140800318001f8000f8000680009800078000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 35016503328) (instOfNatNat (nat_lit 35016503328))) (@OfNat.ofNat Nat (nat_lit 35035384712) (instOfNatNat (nat_lit 35035384712))) (@OfNat.ofNat Nat (nat_lit 5604279157314650429347298820245272625924551409436411394966530091690750874272247410039410384070680021567329298943738526956330764251198213976448228947230570326861884312634563968337537131796252621489688059652707842893457903320378620185049845613105759615424062273016706340177904205008482457646796354510682163935169415059463182085401634499068813519518161933086388853825716867231129810180879608001608099087371349386638791835789962654687711535841728400113664349683723180866563519006132466028438460667523338194335201605977674103838038478937653005074375409465323030805945752983430781270996517723083161085644168615558823803984287317682482891042077222611742396638977802095252343914000082864522708555098355138545830492106686846912342665027177486193683794570920906083298763571447038531879387072715913457628499197504805662589653342039666935955352753656374949553654908733817343247782909087838879608631748915542380358831486003417622768312791587746082116516495318529656867693143979307465834383019015364143727523727246756997331885623354867842970054902685314393562525271867449443237435047554109504159317708865214706403325760598722866601034961295919823931402032672883828708965281685767392108706609028649096688733267790444441893774167829632048966850114921685540065277594949932250507246931329361244682611210844111363543360532952228040297317761561702461166393488090453191730921673399128112593429014793696902633604988146999436761137965326159813139329699116584457205797692393402705274960650516074090601898167258959261471160907217192739975341358746781754805371305486138253531749226479308685370594050738025462592807483924022271446407891640827252365459229613387361562775685682254166272078288727784480361868253607926576401001613102209917812675368773939255262566333463650615656431022323691801981567375576499299523443302030631999430167528673935861649113601095185151675174189876225727511858180875360630345261654688893797561303340678999934675363097361071909251174368089056345595250499430022265607067876196680601338103083344404852352201388298375621428380305754668932271104172131998657660202096165577498150927709965608630756074186055627946579301546923166784800868983747421113412790742120749439056591775527713326613000111429599522073032648957146924636808914921117728022262159399876803758187047140085351069373861182684382642221670827194123459400859863730353299879124595789470101043177587309083056974283305205996502393531253304618784625934487420618524018494589289287049829115447376072362760860312839972264235137465989200310895372027467853377151767703026781639356178120349627402086913033329168006214540580384169628149392785248846129751479177267052425047218499270550182612402755812296597630279266837144012093490243553892755540138412897583985530070039558993391226101055956660544410094431634834219913312430732320694413488025931974082531107672543797794403316548357006647525700221167318817596558822965820283841115481949901880650379616782540181030857058701816550874146155602072972984771786930308847309009500679432591317329966204886533893009925290842740415935326518486558214543711186049328348435913221737478752033920399716901415110469622704826826664114352748078144038237795245499726030211132444891153557652737532793890682196985191132692619246850582076659253620244343504706362722175801866934118786327370389358928519702639832972190738076941792313695128095523203610458866266850812356284584913758951895697218377311479258479037874744239379495360278754991095250969686302369728537745061260641214777337512345701400984294533148960826892519363842219549961968032369408298856232183382350782671412289322599057725398824487601845548244131584873770629465043934642184) (instOfNatNat (nat_lit 5604279157314650429347298820245272625924551409436411394966530091690750874272247410039410384070680021567329298943738526956330764251198213976448228947230570326861884312634563968337537131796252621489688059652707842893457903320378620185049845613105759615424062273016706340177904205008482457646796354510682163935169415059463182085401634499068813519518161933086388853825716867231129810180879608001608099087371349386638791835789962654687711535841728400113664349683723180866563519006132466028438460667523338194335201605977674103838038478937653005074375409465323030805945752983430781270996517723083161085644168615558823803984287317682482891042077222611742396638977802095252343914000082864522708555098355138545830492106686846912342665027177486193683794570920906083298763571447038531879387072715913457628499197504805662589653342039666935955352753656374949553654908733817343247782909087838879608631748915542380358831486003417622768312791587746082116516495318529656867693143979307465834383019015364143727523727246756997331885623354867842970054902685314393562525271867449443237435047554109504159317708865214706403325760598722866601034961295919823931402032672883828708965281685767392108706609028649096688733267790444441893774167829632048966850114921685540065277594949932250507246931329361244682611210844111363543360532952228040297317761561702461166393488090453191730921673399128112593429014793696902633604988146999436761137965326159813139329699116584457205797692393402705274960650516074090601898167258959261471160907217192739975341358746781754805371305486138253531749226479308685370594050738025462592807483924022271446407891640827252365459229613387361562775685682254166272078288727784480361868253607926576401001613102209917812675368773939255262566333463650615656431022323691801981567375576499299523443302030631999430167528673935861649113601095185151675174189876225727511858180875360630345261654688893797561303340678999934675363097361071909251174368089056345595250499430022265607067876196680601338103083344404852352201388298375621428380305754668932271104172131998657660202096165577498150927709965608630756074186055627946579301546923166784800868983747421113412790742120749439056591775527713326613000111429599522073032648957146924636808914921117728022262159399876803758187047140085351069373861182684382642221670827194123459400859863730353299879124595789470101043177587309083056974283305205996502393531253304618784625934487420618524018494589289287049829115447376072362760860312839972264235137465989200310895372027467853377151767703026781639356178120349627402086913033329168006214540580384169628149392785248846129751479177267052425047218499270550182612402755812296597630279266837144012093490243553892755540138412897583985530070039558993391226101055956660544410094431634834219913312430732320694413488025931974082531107672543797794403316548357006647525700221167318817596558822965820283841115481949901880650379616782540181030857058701816550874146155602072972984771786930308847309009500679432591317329966204886533893009925290842740415935326518486558214543711186049328348435913221737478752033920399716901415110469622704826826664114352748078144038237795245499726030211132444891153557652737532793890682196985191132692619246850582076659253620244343504706362722175801866934118786327370389358928519702639832972190738076941792313695128095523203610458866266850812356284584913758951895697218377311479258479037874744239379495360278754991095250969686302369728537745061260641214777337512345701400984294533148960826892519363842219549961968032369408298856232183382350782671412289322599057725398824487601845548244131584873770629465043934642184)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece653_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece653_q852_oai
