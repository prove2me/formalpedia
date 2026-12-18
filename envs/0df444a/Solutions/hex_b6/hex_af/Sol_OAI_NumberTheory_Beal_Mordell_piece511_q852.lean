-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece511_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:07.279356+00:00
-- url     : https://prove2.me/submissions/e263eb2a-465c-4ead-b2a3-53e0535c4d07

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
private theorem piece511_q852_oai : Chunk 22872750632 22876375624 :=
  certify 0x99542426b8f17028bf00952f0f2069cab3f4339205845b49d44c4fb301b8ec3143f83332345392025c2185f8c29d8b12dc702ab1844b73076cc71f8009e9f70d8f3400859e7003f6c09167350deb7f8d6dff98a25257b522e50a6553405790d2f5d0c57530e080599c0d3e1d89f4f5f60e675c0c7de02e833f4439c787a0c5a19968e43769a49002637c036069e8141f8078afc6f9b93aa37dfa72d10166594f68f2d261c833b276063f8c973fac70064aaaddc5d4ef5d481726981abeac58cc0d0eb4e4780570d6ecc959bb82015124801ee38b501123f340292283888c53765c9eaa533530df05dc0dc700fb7b976d29d237fb64174bad80133fefda9f23414ebf129ac728cc3ba04f37a59e00978d2d4b7102c358b43448ef2923b7e0e2805c1b73387a988cb9020007e000164fcd86834c9cd213ed39a0629735ec5ba60de653c7031c7840fef97e2e2b95258061630d4cefd28886ec503abcacf47a32642e76d920773d102f90b196ff5d140104e10b593c3cc2a3fe48090e2746eee77311ff0c0210f059535a9f44fac8e07ac5efc8addca64362c701c90f228d5228ebb7a06be776b8caca7efaaec700505ed484f6ffcf5df81417d5089aa938414cc500171e02b780d3e70e48a0618e1e256aa1f103ac3000866ccca81e3e1d7a04d531ecf741378c08c303447e82cd3191a6c36181b6bd7c98efeda16efc039c197970db0ca776065bb4db7e1228b30300642d8c19fa87b5f805bd41ada0b2d8eb9034db7c7c515bf934b8f92068fb24316bd16282f40d18322b638f3be3c3d6481d14d105044f5e7b901eb2bd8969b38c9f25b92010f2c1552ee710acf40605ea37c2dbb7a724c64816cbed5ebac7b9132fc025571e5ce4baad37600fcb3b2f4ab27fae400d961443ce792a2ccc9aefae02bef549b811dbcd3f1627b00bdae2005f4a3e5dbb6021d12f360c2aee0e3f0997fc13cba94c8333a481acc893e6a4bc8f30fc0242e9bee0f67f5029e569e079cb161368308ed3b0819b914eaee1078fda66809c1f335b2276bab900cfdd2f0b8faa5cf205eeb1b2010feb74aec09f6b6f0f96e61e85b0f708e8c69a00df62c96e155c6a9bf030a77d4b17a074be2ee3802c6547af7ea9014181faacb88e9435ecb73f2bbc264423f950ab096015201e9ea5a989b03f00bc9c604ba5170851b59201bf9ac8129f40ca6e76f8f540730732e1fe57587269292726be9a273b09db3c0caa5304469eec1de386004bb9cd6e9574c39ba7ff44000f7a3a39689586df8da13707430e9e160ecd0306314e7c8b04f99558a01925e130b6d384c216c231540e3dadbf9fd85219c7c768cc2467e31cac1c460d1033608aa2b4155769ca8b02bfa7387b1f331c002ec2cb5b14814abe0802a383df10a8cee94f6033c022aed6c5153258760e40ed850a7d7913a1b2c0e06a9a9664a566593be5ed443d863ad2450301fc8deb03bf77720104b4a11b8cce1578e970a764001935888c1fddf6de028de046aa447c96994700d51b756d9e01766b5c6e16f8137a442fc034e153395ff9378fa26f366c81d3c7aa483862fb4ea00116000121c3b6753f913a7791ca5811fe3864c1d1f64e8f7b2c0bc441f3537b43cd8f96481e340bd02fe3e552bd31c0ce7be351688fc8a5bbe48031f82c985feea7d830c029651af5518348497e2818678515f544b2b58b4503ad28720ab15d241b82044a37bfe135150ee403458bf98131949c39592681a0d23e94e7b079dafc0805120df674af5f5f329605f0c244e4c3f9e59bf00550aa1d4a4ef2cda299203023ab8da2b25c18f401ae5857f019716f9e81557e921443754e7070c00cd4d53e6b9f4fc1f3d19e016c85dc84513022e3d131391aed5232e2ba8604d29d9ce455bab95b85cb01896cbb8b6ed5028882016834980af168bbcb38cb037373fbdf111d1981b9b9fdef888e8cc030e3dd3c72545ac4a86480333a2fe52220bb33aa21503953b7ef660819f940b8693b02edc038a005b56f739f48273b19ae009e152e6d894aee46e3d5dfafa8c71a442d9a003742516ec8a328004480008800078000380003800018000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22872750632) (instOfNatNat (nat_lit 22872750632))) (@OfNat.ofNat Nat (nat_lit 22876375624) (instOfNatNat (nat_lit 22876375624))) (@OfNat.ofNat Nat (nat_lit 4227580227817943165907964094753531142298501987597465300493063234397407802251579802414737033517513005800341484823165827086038399372129038109084428804053386348729545723384624942963349950563491102177527684310688426907743282034164034499811566754153183010979638247291940452259906969138840539281720706427432979052715723077744516405025873618761281723372328822665009875704985826072987116881751844386361468408523637695722621366514675716813806496684063650785744224216152661859363931255038895798691027066847871011625157774707218346371575321670336063623356615128189186522297999090055919109668108588435619934146671156808611233681638864991925406792239037126043113728583442788367220115777083171415042643514223756510924904559533634739568681331705225984799705186961100571016544090346235283918554587718523639833623248551751805230691929414059032806381044915908525972413120069119906458877525824978912095158311352076973446686672576773414015910879003028137517612183199351268049983332804746829821860199874806856441435011076627613073988080552091990719371809979921894179216252702648319591193588622622128703832338514162660999535973535177877624753370225889065244925034680236829438014036143205814730868351631465233403725714588727813793253668109891459104362565064343487014083979285548258003993061563252386031463888109734903413205294742504498164261649909120297466618357360630690621499250263019834251791518926320143686917003881682742175408695782892794982047905307558830012981538992923421929672077700439694200756254218556727122975277158010803832504445917047801674123569468219186517424231312183962044110175392719352330023382070220689209609678573197980980560033549463584870692114576505648439982472660777017667437075118578761390391349642189695635918502464278724569805825972399471392597789897096716562941642926849214962816731184435409617876312237137055840051166489206191080336616150681407516661627853263947974152703485936347906057715920030499803725678370262346818854696763323336771606932976690433329989670434504492829629240917955981165907741699700182905168423100434164413753908832214377518828885357067753362288052599290503666508980046986407645478017196983107472132971571197599766861718688520938530824870633818547100895623526471650376925445275390618514389319336533400787248062356947572623319660809615428930818025243567777061150717256227286734596435827841112236905245557318748961967372892630756467854417951808702919642039750161194957679945519882885813367088626668271850785980775526647193571166185755774908576269844750638001428667404072079902027506568173990662469037244786302957099815485730721358002797275111460295053791486833044335581652502970134746073939737935100685079461537903712314655148178604313890260548307420328244758189251854346365106384380938540144750823498471002343017232618134206184474405772356456660614735232373708350293846036737231549277864387047789493389546477148866145599078983889140927276325803624949652725269678974511029495912903830592619535421431991958058579615679916825739659058076780460468024021245335803343749198073811347191542406916296691176669966469102037532998681328365303747086478236772410461413520423196937327269292488120856030190932185217581118824112426687754736610087650147122908439098753454490954889352701234995849559450870714580335477912049059050074614484237942895061224744840873498399937559444620627862254644633391883969712310731757208008001962203077179735925035552027634166931662393166425797411607263440882125071768503721025830463496189180826759743184616746187715079238476783511989120894348251332309344716267134544292998257568024940453446638016414446239117213965560673921453054515216389) (instOfNatNat (nat_lit 4227580227817943165907964094753531142298501987597465300493063234397407802251579802414737033517513005800341484823165827086038399372129038109084428804053386348729545723384624942963349950563491102177527684310688426907743282034164034499811566754153183010979638247291940452259906969138840539281720706427432979052715723077744516405025873618761281723372328822665009875704985826072987116881751844386361468408523637695722621366514675716813806496684063650785744224216152661859363931255038895798691027066847871011625157774707218346371575321670336063623356615128189186522297999090055919109668108588435619934146671156808611233681638864991925406792239037126043113728583442788367220115777083171415042643514223756510924904559533634739568681331705225984799705186961100571016544090346235283918554587718523639833623248551751805230691929414059032806381044915908525972413120069119906458877525824978912095158311352076973446686672576773414015910879003028137517612183199351268049983332804746829821860199874806856441435011076627613073988080552091990719371809979921894179216252702648319591193588622622128703832338514162660999535973535177877624753370225889065244925034680236829438014036143205814730868351631465233403725714588727813793253668109891459104362565064343487014083979285548258003993061563252386031463888109734903413205294742504498164261649909120297466618357360630690621499250263019834251791518926320143686917003881682742175408695782892794982047905307558830012981538992923421929672077700439694200756254218556727122975277158010803832504445917047801674123569468219186517424231312183962044110175392719352330023382070220689209609678573197980980560033549463584870692114576505648439982472660777017667437075118578761390391349642189695635918502464278724569805825972399471392597789897096716562941642926849214962816731184435409617876312237137055840051166489206191080336616150681407516661627853263947974152703485936347906057715920030499803725678370262346818854696763323336771606932976690433329989670434504492829629240917955981165907741699700182905168423100434164413753908832214377518828885357067753362288052599290503666508980046986407645478017196983107472132971571197599766861718688520938530824870633818547100895623526471650376925445275390618514389319336533400787248062356947572623319660809615428930818025243567777061150717256227286734596435827841112236905245557318748961967372892630756467854417951808702919642039750161194957679945519882885813367088626668271850785980775526647193571166185755774908576269844750638001428667404072079902027506568173990662469037244786302957099815485730721358002797275111460295053791486833044335581652502970134746073939737935100685079461537903712314655148178604313890260548307420328244758189251854346365106384380938540144750823498471002343017232618134206184474405772356456660614735232373708350293846036737231549277864387047789493389546477148866145599078983889140927276325803624949652725269678974511029495912903830592619535421431991958058579615679916825739659058076780460468024021245335803343749198073811347191542406916296691176669966469102037532998681328365303747086478236772410461413520423196937327269292488120856030190932185217581118824112426687754736610087650147122908439098753454490954889352701234995849559450870714580335477912049059050074614484237942895061224744840873498399937559444620627862254644633391883969712310731757208008001962203077179735925035552027634166931662393166425797411607263440882125071768503721025830463496189180826759743184616746187715079238476783511989120894348251332309344716267134544292998257568024940453446638016414446239117213965560673921453054515216389)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece511_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece511_q852_oai
