-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece536_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:58.500062+00:00
-- url     : https://prove2.me/submissions/2bee36f2-0827-4601-8305-991b2b175193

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
private theorem piece536_q852_oai : Chunk 23283943856 23291388072 :=
  certify 0x359489c65a4d0d40e4101a1c0a2bcb61d66ea9f92019617a924a1f0a2784c703154ea744d82a495b823806618bd716dee8cf21c500711bb8c9aeba5d0ba8a0510e0743b2126dcbb037651f047508b0cdbe181d10d9cacc16249e56c500d86dcc8cb40ad25d81db7815b3f895f2204103b286826dd2c0d1d8acd9a06af83fc90f864197b04055c242e34b2d7d15e80fa473f8ed641746bd0094986dc811c044ca6759a00c416750474d5e6ef040cee4ed3650ca0d7368607bf708f95136425fbf02653c26e18f69fda66181c849fdeacb6642278450152f4e34662c7c697a02da7d4c9b10528778c303eb9c622b73f5898682013d8e07b7d23cdf679140047afd56593bbbb278607ecbc5be605eacd8843034bd54290dca0110661802dff04dd666b7f15111c0c852b66852bd8d45698e0099e8aaba230b26ea714010e87fa5b691f4cf538e0400163fff0400173ffeefeca99a8f432218376c7031b86099b16ccfec5f81f029b8c2dbaf3f4fe31c08721481cd13c316b46281bff83c56d346d30b9cf2c0701060d69598258c94e481a1cff7ca63501faffac90237811d54835cd8f7a01754a7fdd8190e600cb240c0cfe01b400b9c83ae280a4c772bf4aae342630c09f70a6e6a58d27feb86063e4cf0227077578c7140200ae32365baa76e060d28c453fe81a47bf00ff07ca268faeb4dd81ac5fd823a93a5be4a3fcd030a40641cb063a375820653457f2099979b7036b9ca29e5aa04be76181d90e272b10f2104b30c0db0a6d8088793c61f8602030199807c8f4ec464fe18a01a246b8903c694bfbf029344f74a8088d7a6e1811af125b055224167af1c0c34ac6ada0a97ed2278e065005077b13d53c4304021ff3c7b7abb434860815ffb1fc623dfb38bd008b9ee103c6687f5b6d9206745852295873966d3c703234ebf2122d69ae638a06d763d77590ff386ebb240327fee36b5d67639386007630708d246c0daa1c7006248ff4b42ea0af5c39206b787627b247ea63e4c703ca5bffc742a1256798a004586ab0107ab1f9e9c703dd1a6f02695b6cf6e18069c33d4be368f87bcec9015b4bfd4f682aedac58a0141cf3d172b0cbb874c701f06cbb6152f44dcd7f92040017bffedc00183ffec6f25306a2539b88b299cb021df7e0549c644f0cbae9a0488f403b1b5db47f30f240dbc86f1284cf4ca90509603bed2eaf8b5bf89476f240f10245b2356fbc0e7d8e011b714a9f8bb2f01b888ac20f10acc6d163805f8795f7d8156d4bcc503eaee4a3cf7f38cdb820568cdece34a23378fc3038cd442ff726bf99c2181f934c316f0bb03eefc07abb5d46d3d323106080d1636cac83a8e9f1c103da76d73eed1a4898820750d22a8a1c3bb5c0c300c30d5d59882924b048a06a6b844ad8468681c71403e23a8d772111da8648e07524cc8c6b5cfc239040eae37149571d4428b28e0603025d298f40e86bfdd1f638198f48228093684d1ac5034850c970e8ae115e5392061bbac9091ebd115704099db9519ecb6be86bd24818b06e4382b8771b4f31c0800317fff67fff77fff180006800048000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23283943856) (instOfNatNat (nat_lit 23283943856))) (@OfNat.ofNat Nat (nat_lit 23291388072) (instOfNatNat (nat_lit 23291388072))) (@OfNat.ofNat Nat (nat_lit 1451729437683887022289931472334144164353892770191169022916167864381650867515797613989247217774915356618501116354990650991700908514813525376433047091916107187394419826184384942730049447919334825664258075579817629208528081080127308439847180803885335804615944875021083364817438068242016656806991027520814827904806333316493509256770481090720258524946007255833027017579473991586832825681408176957262916809012549212221936162724868002567957377047891341640735104410329992153501725027555860065478707819533899269941621504850713597656552687281128771636112225675377567609163433531608161749825056517124587266321477664989046904528140463346463832237619886156503662565209094949377173710533021173249852254711522333306604893697351502266704064908034965842191786722733979462108043184968777821523141242080312778797149107364337977729413401481770572993623028817290901202193797791880701270308517314417238116225242579870659869347493227624850280511575127819394450602146546056437308676424973147113521280624626895516043537962923391212181760714667182394870961111917028894362049842237543299209441285995351992980388490657429180251657479808128219295037211407787376877190678469608342884111943145220593931150821127541291609156252844670730220530429001324681638245781231565944314611970543935868952626933952905989013621557993886547209951542790430534481104055596151227879456277173381335122226049556336577060018402947927556659049804152298866118867611900333919735914071031983637075161085678755292691158774804231906685253959504178234436255379920252255360774305367874835235882166909953148206696491996303060121930522291629885304549073986846650535756907281072234738051194800159330244030253528225702991453951539645016737069177327709158617121143177955282157121979482768968845490343995560003497019677402951253463068952264690641340867180569460712977128649657342364084976646253124185483554830019483135436894230075129207783544591557743577048629614091019678946829179578548082783690376195911904830998535075910152737237641634249595101323526059926346237352250176508074459063276869783594085703803162477112329913604228556297159859809556689982972810599093951408198189191448231885833472024839304402209558143631087201545297142073601917133673082799787878170206147791947286195690497206462972405827687992287519231946208506250840043000130455874561170162330726861275084492987330738184374213987151719548835624344338354256454698542873490502678607500830017877568863065686734038488565916344378094069636024260299758502192753337282152347030149789573038172568490966430100650460439826623688013411549829529434528683712773654106902039422931549108933175654628467055533427048507384606814720337426828553919393376020746394929377025339163991014557948565701804481934806771989741573) (instOfNatNat (nat_lit 1451729437683887022289931472334144164353892770191169022916167864381650867515797613989247217774915356618501116354990650991700908514813525376433047091916107187394419826184384942730049447919334825664258075579817629208528081080127308439847180803885335804615944875021083364817438068242016656806991027520814827904806333316493509256770481090720258524946007255833027017579473991586832825681408176957262916809012549212221936162724868002567957377047891341640735104410329992153501725027555860065478707819533899269941621504850713597656552687281128771636112225675377567609163433531608161749825056517124587266321477664989046904528140463346463832237619886156503662565209094949377173710533021173249852254711522333306604893697351502266704064908034965842191786722733979462108043184968777821523141242080312778797149107364337977729413401481770572993623028817290901202193797791880701270308517314417238116225242579870659869347493227624850280511575127819394450602146546056437308676424973147113521280624626895516043537962923391212181760714667182394870961111917028894362049842237543299209441285995351992980388490657429180251657479808128219295037211407787376877190678469608342884111943145220593931150821127541291609156252844670730220530429001324681638245781231565944314611970543935868952626933952905989013621557993886547209951542790430534481104055596151227879456277173381335122226049556336577060018402947927556659049804152298866118867611900333919735914071031983637075161085678755292691158774804231906685253959504178234436255379920252255360774305367874835235882166909953148206696491996303060121930522291629885304549073986846650535756907281072234738051194800159330244030253528225702991453951539645016737069177327709158617121143177955282157121979482768968845490343995560003497019677402951253463068952264690641340867180569460712977128649657342364084976646253124185483554830019483135436894230075129207783544591557743577048629614091019678946829179578548082783690376195911904830998535075910152737237641634249595101323526059926346237352250176508074459063276869783594085703803162477112329913604228556297159859809556689982972810599093951408198189191448231885833472024839304402209558143631087201545297142073601917133673082799787878170206147791947286195690497206462972405827687992287519231946208506250840043000130455874561170162330726861275084492987330738184374213987151719548835624344338354256454698542873490502678607500830017877568863065686734038488565916344378094069636024260299758502192753337282152347030149789573038172568490966430100650460439826623688013411549829529434528683712773654106902039422931549108933175654628467055533427048507384606814720337426828553919393376020746394929377025339163991014557948565701804481934806771989741573)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece536_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece536_q852_oai
