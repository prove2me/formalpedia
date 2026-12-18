-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece397_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:57.730155+00:00
-- url     : https://prove2.me/submissions/8babf242-e047-4a83-9b33-fe8cab1375e5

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
private theorem piece397_q852_oai : Chunk 15209356660 15212858429 :=
  certify 0x30002effffb883a96faf03578370c5cd02142b2fa9c93226ef16e5812fe4aae271c128fd30c0eed6fd872d464e2799e96034df67b27900fae63d1cb01df7e0f6f1b1923c84a6581d1409db989684d8aa71c08295999f6633dceb92196001181b0b6e5a82f467b240325163579c5cdb1a0e280ef2b40bb2d09b37275b2c08adea14848de5927338e07061ad54ddb9f61750f240d4d1e6f60537cfdca58e064549858a391082134c7014c22f3c89571a1c6bd9201ead5fe56448c65bf8124067581dea50a8c96960818d599ed45143e88bdc5027a18a39f23191219ce3819488f771849dc4100f1c02aa5cadcc091bd4be58e05834e7a9c9a39f1f83140e657a5389dc15408b62813709d36133a1f5428f1c06a96a67cbf5dfff37e02a6f0d621cdd4df9c7140c1e16d67e8cbc2b12e28018113d6c73f846dfc1010206366c9e01849de181de1a66121eee43cc70c0af31d52f2cf95fbc38603f11587cd954edeffc301ff90a719588bba27820639d876184ff3f926c301cc056b68847545fce1801b18e20c28d11e83c1023f4462ab83deae13e1819230e0e3b22938eec037c7d1b580dd3d526080274a7fae89f85049331c08dfb62b7035c5d9760641b87967e1828efbf005252998b31222d321f6580ed7d58a572cda42ec034df0d2778ea368c5699606e0bfcd5645ffa78f40d6f8f9e957896365e818da92fc9728189b901000ee418f2ca28cf98a028187259085c05bbb02096fb6e9992169dd804bbbfdd509ed66eb8c500d7d46a20d7e5828fd3205aa04f4094f39f5af6dbaff6b8c7f0e6c59bb40b8a06649f8701e24716e40cedb941b1bba8a9c8177ce43c4a42bbbcec10113d382938927bd24a02556b819cb72a9711cb62dbe2ed9ce8c54bb227256bf92a806feb4a2f2d3128dbf645082c9a9908b827fc66803e9574519b09b44bd0335764fd6553c53e809258050cc18280879d01b332c455029c8dbbf82bed4db77ea56eb5a493ea74f7ac9009cf15ca69d16e504099206abf1da48bc194b6ef0e4a9b11b87722008149a062cddd0be32d446f3f011f2ff881279f691d7638070d6c8396971ff1174373c012e6210191cd565df70c8d07fde46f04f40ee191a0ffbc8de09e807571fafb19d8dbb31658d4c03d6005c7fe84c5a718a8074248df268985b1c0363be7ca230e40dc804fca660b477a17e5ed7cd025e6e5f8351f6d96debd30b09c8a1604bfdc903ced88b4b908a01720191e054e4985a290236cb03f99528460a4961af036ebc12bad6900b43012ca95f0aac1a07588d89a019f4a489e25045ae3e10ff116701e2f831b86011fb67027e007cd6bf00d13f4f59974cdf69779206077362cef1faed258390422a5ad21bc2638012477dd04be008bbd00ee74fe482d374cfabfe9a07a0be01ae43ab313eb21977786636bc458e681d6d2bc21405b0faec03c78e0e3e494695cac8b56a8151e374e1bfa4b0e79c8a2f82c2207de4820127e47b7c4d9f87c67bf340bb801a0d52efb69c784f7ecc421a6b751b731c0fcc20d00efd4580922887bd68fc2e34e673c01b87ecaf62d7f97b4228182ca9ea89c955f8a38902bbdd9761b80fd94019d837a3638dc78bd7241cb926c4280b7575c0c3d17fd16725d46df799bf37abb4d6bb0f2edcf8e0f96441a0c206c3db33a1e9f2c49ac190bfd7484f0367b638638525619a0303018080c0d85513f89682782de81b6199c19abe43cf142b4367694cbee63d8140df5747ea743713c9244ae625bdfe64152ed7010473ce998e123971f771f9fd14a436281d311b1b1b02d02fae6668b2087fe62a39a9c8fa3040263e908b6cd5569d8685616486890ef18cb00dc741cef4cccb9828207e42f0723795f4981e6de1d66a472f52f6008fd9add2bb769bb78a03e55ca06ae2cf0ed700dd3ddee5ac83aedd7dd7aaa3c79ba5082477c6d01baad6530a36d834038939cd435dd3d47c1e2073acf015281edbb8a7361ae240479d1a35a3e8b003b726a9ec8e7ae7bdb9ce7b365604150eeb332e473c012130bb395265000bcffff9000bcffff94f7b1ad7f21d3df0ccfcd025689e11a483bd0b3976581e1ede668f18f4e12fc08005e8004e7fffe7fff980002800008000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15209356660) (instOfNatNat (nat_lit 15209356660))) (@OfNat.ofNat Nat (nat_lit 15212858429) (instOfNatNat (nat_lit 15212858429))) (@OfNat.ofNat Nat (nat_lit 9134298311706411299426940749619319849135125115788259420957405141311339852419569513525946355238699195124509686866175968924556699338948078180395305942963212023536069815790721629492153064291627595153832719409432765174029337981919579238405735091288571376686373591309356726031145864047319991628756285350993900427416317326594121241308789328880276177774991816290492696208678452281121657210694550544545928488598984237604022822960124969033130867660226363572468011049872553752629296165549535781625140264712949662234852167884185400901187055101852505461428009015542301448641700401740841607263298395324023017977284077311204817044778108579243350295521272097015422482260024963738715712908771313568580447287724841343037049748297262556111138010131980244522903742244072183505020523274154927112775070272854772256651757757590140555205040803704769740126503915548602427952085516315417617889406593108754073756678178260670097136639560286066030964693099421086425018825774228475053457874908410792740019824840650644626274082254998522645824341951189575329983169344082889677291639543412643388112363247032245226616605637066182582285806947265295721726922984978078814971084119303218381237991397320423149050781243917395076827628619942800607665839960248712058818311256352354094464238871744304318927583732506049314205362254829537754636579789262812062067179319502039856960083170718144544621419496313665052515300160368674645441252875935924296650392929601189846742002116380593267136317153391725957313814642445663108334210708954936328264484671056862598048963332312633773874261168398348697356644977325904765071208120705514379216378323702333466037688436058732298813137560095588695719254251865766938406770682426880395134376157335892587236842664347374420864221951470697422578544170154429387985423109761660448191983502325015336602120473480561396654094285019172793900281380779750518238885222220161225611710083310975809483335937271209465985060281269800603414176208089776646048498105859405227832709067093094975181390162580636800761829031387499762098469659930109706465530790574146334782960288215524632424489660386760903196363942186256872427482587306111506962181459322583274832605938216758985007726594345993546101133082076436308633208293601412065281341699308144696665247681409853806013481744722981485426426422855545149214324213701660466302133414532390832788195930992744121660722170630235214315683321053062355154820605252375616301048982382221790918055630241534475854848850517897028292624472758291239731931731749267537034977244451768044868644963521740193947824562326806901958913769093646774948858386642371900710159892041505300995011928455965652267692433770290727948640423894932447354805157321829094945083270945546345749871418136050463700475888422464919507391004182798495929085741850168767002519179145557683226164092571509482983929749506514759980173894200056116633042365871308230047507412403190334789902515189046949497180364893212686347834762657269166712878013801472901319771046737464426351292146909229043898774125659294279561236644290844315992970798594005643279117884600824138387502700142409991514480488652422493388193641211347177719154750336488899382154740709633250776612730739238557321702151807620236833335313663944437712768290867070760462569784435208904618327566654068388217248642499262108760601538189507207966635003609392542482905814750922833780459322675090090005629339829868191047073589403953932521762758317780709009457423855187665527026341591252259228067864850324255428028201861662604533541033293456968437560303706732156983187431795849485295259271208267121698266863972978084755338120851650093136134367607343056307521359103110560758274049474854558417321185365598493830704462341387326464680525827) (instOfNatNat (nat_lit 9134298311706411299426940749619319849135125115788259420957405141311339852419569513525946355238699195124509686866175968924556699338948078180395305942963212023536069815790721629492153064291627595153832719409432765174029337981919579238405735091288571376686373591309356726031145864047319991628756285350993900427416317326594121241308789328880276177774991816290492696208678452281121657210694550544545928488598984237604022822960124969033130867660226363572468011049872553752629296165549535781625140264712949662234852167884185400901187055101852505461428009015542301448641700401740841607263298395324023017977284077311204817044778108579243350295521272097015422482260024963738715712908771313568580447287724841343037049748297262556111138010131980244522903742244072183505020523274154927112775070272854772256651757757590140555205040803704769740126503915548602427952085516315417617889406593108754073756678178260670097136639560286066030964693099421086425018825774228475053457874908410792740019824840650644626274082254998522645824341951189575329983169344082889677291639543412643388112363247032245226616605637066182582285806947265295721726922984978078814971084119303218381237991397320423149050781243917395076827628619942800607665839960248712058818311256352354094464238871744304318927583732506049314205362254829537754636579789262812062067179319502039856960083170718144544621419496313665052515300160368674645441252875935924296650392929601189846742002116380593267136317153391725957313814642445663108334210708954936328264484671056862598048963332312633773874261168398348697356644977325904765071208120705514379216378323702333466037688436058732298813137560095588695719254251865766938406770682426880395134376157335892587236842664347374420864221951470697422578544170154429387985423109761660448191983502325015336602120473480561396654094285019172793900281380779750518238885222220161225611710083310975809483335937271209465985060281269800603414176208089776646048498105859405227832709067093094975181390162580636800761829031387499762098469659930109706465530790574146334782960288215524632424489660386760903196363942186256872427482587306111506962181459322583274832605938216758985007726594345993546101133082076436308633208293601412065281341699308144696665247681409853806013481744722981485426426422855545149214324213701660466302133414532390832788195930992744121660722170630235214315683321053062355154820605252375616301048982382221790918055630241534475854848850517897028292624472758291239731931731749267537034977244451768044868644963521740193947824562326806901958913769093646774948858386642371900710159892041505300995011928455965652267692433770290727948640423894932447354805157321829094945083270945546345749871418136050463700475888422464919507391004182798495929085741850168767002519179145557683226164092571509482983929749506514759980173894200056116633042365871308230047507412403190334789902515189046949497180364893212686347834762657269166712878013801472901319771046737464426351292146909229043898774125659294279561236644290844315992970798594005643279117884600824138387502700142409991514480488652422493388193641211347177719154750336488899382154740709633250776612730739238557321702151807620236833335313663944437712768290867070760462569784435208904618327566654068388217248642499262108760601538189507207966635003609392542482905814750922833780459322675090090005629339829868191047073589403953932521762758317780709009457423855187665527026341591252259228067864850324255428028201861662604533541033293456968437560303706732156983187431795849485295259271208267121698266863972978084755338120851650093136134367607343056307521359103110560758274049474854558417321185365598493830704462341387326464680525827)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece397_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece397_q852_oai
