-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece231_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:43.244483+00:00
-- url     : https://prove2.me/submissions/8710ab4e-0a1c-44b1-b0b3-5dd3e8b0fe2f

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
private theorem piece231_q852_oai : Chunk 7561949480 7562547868 :=
  certify 0x1a8f5d0aa587abe9b548e0665529bcdfce28ec865a925787cb8ee4189488e060083258abd25d2da4664c4c247b25502ead17c59d1cdd51d7bb7a9cff631ec1c215ce251943bf14bb4d3ccdb4ed06547e8ba68b0f5cb4c2b092c0ae29ddcebb4b186daaa661b159908e9f0aecd0346e0c79d6a07b9f7e18184565a5033fad86f91f9f059a09f747bd4a47f5e4e8ccc9457037f4cfdce4d54d97fa326bdc3cbeaf74f2dce54e8279abe4f943cd35c180ccd037f4cfdce4d54d96dbd84100d1fe202a6d91cda09d4a79e66fdbbcd192c7030eade2cb12518583e1b2aadd604646da5340cc3b27957f6f8027606c575565cdfd993bbbf6353ec0b18cb83b72ca490b6d4a149981a09f75c3d325ed440d29222d33ee1e65c5fbe7891e045a48b2315cf030482d74ecfdf1bd268a073e9598eaa28ff73b037026757b67ceb6fdd1b9b7db312845414d2b712ec16b55ce430bfdf2ebc36f7f5ea817be5ea4cd3d4acbad904388c7fc68ddf0d5971d65bc7b1cf91c90c37273a976bf99fc7f75981a481c4192e710c6ab0fc56e7d43f37612c1c309e07ef77c215f877ca0f40af26c997cfcc0fbdac91a42cec77214d78ab0630313242a50356f290dd54b8bf8ec288192ed2d4839a0834eb23100c99f53d337ad8a078e8de7255685093b02c3b162d0888ca052f1e5e1fbd7bf469404fa50ae6431d62694ec1c8c0d7e4805ec2f84bffaacc0ddf582b4ceaa8509fe38197c55ea768ee320efc0b573d045164cb1e94e40e8de345e70da0f2e0d233cda546fd2242ee8a2ad0e9827818190038aa5eab5963b57917e42b5b7392481d512ab639a81a438fc0d511adbf1f70d3c0888fd50cf93e2515413e4f727543a80a7ce63f71e40496064f2d126f398b32cace6cbe50730e776065ab6790aceeea534941f4d7b58728b0d698727a83f434a278cd77383e6a3776ec03d703e64a36237523c5b7762f522b2ec9a2af17552c04690fe4faf24166e7e05ac73168a9dcf824e72d7357d2d104a6dcb335af923a3358a427380e2af3d7539f4f7d5c0247b95e9d61639a79907322a7ace5bbbefff766fa9e4f75ab088522cd756bd28c23865dba94f00f84b848ad7c97678ed601972f221c06fc0f0740cb5929cc44603142f509b1300d579dfcb2a71d564969818c82dff4709e55b8f3ac5eb361cb43dd3388a070346e8ae91913e43f03088a24c31f90c0d57918a3c6fd8e0cc04afd49f25ea2b373ab276ee7e26a9206e8a6057d76c562869c90e3cc91d0c9329eec29cb57e28fee14b573b31085c30189d50d6a65a0f2b32f9f2f8a20522f0ec2df242ed178f043d7b34180f8a692006bab042dde66fe95040c6c4f28969ed395d6ef6a8c1f2995fdf12fe00fe829d5a9282cbcc5c8e157ce9a045a1df36aa4a39228da827355cc6214ee48192eccbbb969da841b0c0aaafacd7ce384ed1b3b540af338dc1fb1268412de14c9716998f758cc70af462a819dd57742169bb302d523acd13dc8611c9604fb2c1fff32c00819040c0a5b7407960f0b4122d5f94324d1106ee0dc949ce83b4ec0f4836c6248a017e87fcfdcd62ecc6643077871962b83eba581c14b1963870048a1c102e0f24a5ecf64237c52b8a3213dc0a0f02966a52a867551758d616c701387f576881dd55f6ab53d4bb431408d534469e39828605d8481bd52bbc6b939a79d57059f9e6327424df01c2a4561e29818ec7bce5bdbff4b02c1384d9eb4959e891cb8b9ec2b54b98e7cb01fed9e731f51ca1638205656fc3968e3ecf76ca5347b5eb3ff3bd0169f3bbc56b61db4e73e4bbdfdc9502927540ef4e5148a8a33d1c7b9da73a01dfd878d41ec9dbd4aadecb053c35d04b5075790d1e7c42450c2b1c0d0154367e5595da4000b3ffffc4529a0b649395bc7cc3340e204da6a86beeeb26de480b2c274ab60b3db9efc0b09b4c14fdcc0637478e04cd60d6b8fff197cf40b8fb0605cdf8776c6080df54fdb616b92771a31c0a22f4c9dd9e114917e04d935fd1033a4472f7bcb02319888cc3658dcae3e380eaa0cb5a50b1e1390299046e8cce1e7af3160e781d657972cb46b710cd0c0cde0558a855b9f6850e4813f8a07f7be8c06ca4103eaffee551e7aeed1f80b5492e44079bce26d1ca5102b5dc5dddff20596d5e9bfb9e83695035c101133a09ff3fbc96805c7cfeb818fcbc3d1c1774cbf800c4800227fffa7fff7800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7561949480) (instOfNatNat (nat_lit 7561949480))) (@OfNat.ofNat Nat (nat_lit 7562547868) (instOfNatNat (nat_lit 7562547868))) (@OfNat.ofNat Nat (nat_lit 17348163266767156600514836055304771865442611740523534882840056141805435178278193632916929866664980010940392654745875927905886086169711221005298716114784758172369960974220325763111697021701359349691311598754355600361977550585830249536079365186858236268995920329641265171150110689321077243112878371810158364822032294357026261354192354718475135267066200937949522678905618910637867575586063333274708696288335771020664853685028642551673408473353894670295194578718902260905273646094529476188008909489528276866464560568703843251825532528526353292713887871702907378761227228741981488488465701635871554935602483246585063558617262790328300583597121128483300356594482309464421945252511776372300086402794755181645335226144835738458370515837469497947935103403378724743271891226878865423276446933584769551053899053607483316253737500403882598487781092719632743511598289412700277500451476362789955039281304421109431944313948161672361905734185695018806335803180537670443173288670078365756217436444136769952536770238214340989775856760040229568533136828405666896324620147032311737528307922283651846767230857664032870451512259698062307468711025372661762598762430664313285988172255272182306671013259607807417849060963826694511285757561060107809535560411791640098369771947043974531782929846977598626143084695142933778133118655581155793822885258671229543822396695085212083537319125506628389148772865290835726697591882045739838849850359341347312823956419506615398232924679660252426166691982690419850406718456034839089328123957214155390945935580958230687337199982537991236422982650543542067377321187175029834550570556209618306896199162615722494055299014605416182755185517863870814190723562892492924658698211818869575793661028573958789476196547838399881944997365557877717940498973568021535270197274620926736630730544971529554432380228665460924546537502889439152382013147496652459478664330676807895404010110510010809981466990044810707122027608708621260120187908734724245589167782858660147270852386543314457579796065845513505946020470761330071926996278902437968608326162191655032985092285388974819120910644314705371706796690058376375962482432306492865133153275211707952501278657590641783760755654276884793530805474434906881268231043448962830860060939116484037669374421864889420265778656020809262329531252772002642937187543552913604695670942420145404753613312332804160233231055478755124772259851713922898205631557339510376855295759171383656829176024133347638270521759407775684881129568494966719835507528865979872673847065575779408842967450162536713149713340228961881834839682256483930294218516791446343584801120393483090483309311565590931772699174643040934848760998239509245990454263443437150145780551526195887981640164443571558325322464130517733391131014175193566682649585119549137883718318953964632157647291250017088320102952937113956140691092569201818517321907517375311658775453122149029094722091584626586935998393386256786720673666274187713780026189417072730119228361077803841012864784474836748640516599605028794685105934115373935613795119018159770266489205056785037777096911000999369546896822129617486960706740957144361201386542008003267306512331825789506618621728668813272173834862238231344075672753385430638030070373007921645113467422965624000420046087601740372177330029041194771439176439550676491633569005974616795472609835450590629202672373928631785415126958053904106410920935305093641795967815731178536091614267576108690477639294307166321992256235796658763784516611602554703574971654653691228469117077005992462120200555984423799384583535744592308265871797860814330867569245638597637598209667411666764199117760332130311903378008237393677382096306622629088500617336948636018803256703575006175660448467155361145785664452768688929215172171573339067429433501578899731908494392922131445449734648628090534713421788156208535179886593) (instOfNatNat (nat_lit 17348163266767156600514836055304771865442611740523534882840056141805435178278193632916929866664980010940392654745875927905886086169711221005298716114784758172369960974220325763111697021701359349691311598754355600361977550585830249536079365186858236268995920329641265171150110689321077243112878371810158364822032294357026261354192354718475135267066200937949522678905618910637867575586063333274708696288335771020664853685028642551673408473353894670295194578718902260905273646094529476188008909489528276866464560568703843251825532528526353292713887871702907378761227228741981488488465701635871554935602483246585063558617262790328300583597121128483300356594482309464421945252511776372300086402794755181645335226144835738458370515837469497947935103403378724743271891226878865423276446933584769551053899053607483316253737500403882598487781092719632743511598289412700277500451476362789955039281304421109431944313948161672361905734185695018806335803180537670443173288670078365756217436444136769952536770238214340989775856760040229568533136828405666896324620147032311737528307922283651846767230857664032870451512259698062307468711025372661762598762430664313285988172255272182306671013259607807417849060963826694511285757561060107809535560411791640098369771947043974531782929846977598626143084695142933778133118655581155793822885258671229543822396695085212083537319125506628389148772865290835726697591882045739838849850359341347312823956419506615398232924679660252426166691982690419850406718456034839089328123957214155390945935580958230687337199982537991236422982650543542067377321187175029834550570556209618306896199162615722494055299014605416182755185517863870814190723562892492924658698211818869575793661028573958789476196547838399881944997365557877717940498973568021535270197274620926736630730544971529554432380228665460924546537502889439152382013147496652459478664330676807895404010110510010809981466990044810707122027608708621260120187908734724245589167782858660147270852386543314457579796065845513505946020470761330071926996278902437968608326162191655032985092285388974819120910644314705371706796690058376375962482432306492865133153275211707952501278657590641783760755654276884793530805474434906881268231043448962830860060939116484037669374421864889420265778656020809262329531252772002642937187543552913604695670942420145404753613312332804160233231055478755124772259851713922898205631557339510376855295759171383656829176024133347638270521759407775684881129568494966719835507528865979872673847065575779408842967450162536713149713340228961881834839682256483930294218516791446343584801120393483090483309311565590931772699174643040934848760998239509245990454263443437150145780551526195887981640164443571558325322464130517733391131014175193566682649585119549137883718318953964632157647291250017088320102952937113956140691092569201818517321907517375311658775453122149029094722091584626586935998393386256786720673666274187713780026189417072730119228361077803841012864784474836748640516599605028794685105934115373935613795119018159770266489205056785037777096911000999369546896822129617486960706740957144361201386542008003267306512331825789506618621728668813272173834862238231344075672753385430638030070373007921645113467422965624000420046087601740372177330029041194771439176439550676491633569005974616795472609835450590629202672373928631785415126958053904106410920935305093641795967815731178536091614267576108690477639294307166321992256235796658763784516611602554703574971654653691228469117077005992462120200555984423799384583535744592308265871797860814330867569245638597637598209667411666764199117760332130311903378008237393677382096306622629088500617336948636018803256703575006175660448467155361145785664452768688929215172171573339067429433501578899731908494392922131445449734648628090534713421788156208535179886593)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece231_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece231_q852_oai
