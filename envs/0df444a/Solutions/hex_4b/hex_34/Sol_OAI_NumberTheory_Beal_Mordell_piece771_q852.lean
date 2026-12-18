-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece771_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:52:09.986213+00:00
-- url     : https://prove2.me/submissions/044361b4-36f6-426c-96d6-d080d8621304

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
private theorem piece771_q852_oai : Chunk 52844541376 52894975456 :=
  certify 0x18000a80002c5499d1f3c9a63d71c648064fd032314dd88e4c1020007a0000bc6c278b6e0337c7fe5e5818ffccbbe7dd966ea031c067d63cb18f6f3eb82164808ffaf8a1b74ea991eb1c03f9fbb394e99315c818fcb2a3a913214f290c0d55184ebfce191e62be481c16bbc7a4e3b06c6fc03d9e18400bf020eaac24807f07354608b661b8fc08001e80002b7c27114b7689fe0776481b487009ff28ad3a229c901e8032a36e8d88f71e8a062eeffe0614a58c80c300f5475256008859806890e04f0ae53bfbd0200076000076f9438825f5abd6476381857bdb8a00cb6369a31c025541e21519c01097e04000ec0000fa36ec1b60a72216dcccb01a53b1287dbaa46ef6d92075de4997f19995eebfc703244e831662dfec7c8204000ec00007c44d1d01240738c3b3cb016cb966437e8fa26382061fd38e24ea76755693240be0d1e247ee8bed95a281be48f51de637dc01171c07319d0e54e2ff7dc8043927aacf91d8cc1ac50100b37c248f286ab361806c68d241c0d0b58a30c04ac37e44bb7a4c7af68e0173ad77a168930b3f040de3bac59a8aa315c81b05ca724edb8f8b21d1c0e2065abfca8684c7604000e40000688af9dac64ce5802d5cb00a77747a4f488c3b1f8100038fffff9fa0817149a56c10dab2c0c0a66228bc864efd36d960073a32c8131567263f1403c1995886d44525bfe2806ac88a07e513182510c0e8c3538d954d2c751860115473398d319d69f040353b8278b42415b06c8e680757f9dd908155a0ec0ff1f7167adcad6106081eec387a8060bacc08001c7ffff8b05cf701ad76dd823796063226acfda3c11671d7cb00fccb91ffd94716e4da381c570a80ad31857e830c03800d961ce3b65b0d8606f19877980942e1ebf037fed1a9032a6891d8100036ffffe60ff3b366b5036c17c503687d055553dbbdc18201f1959fac191fb8d90401489640e0a5a94dc8100036ffffc50c89f813bd6165d2c92c03ae17835f3d2a0ea4c648124ae7de4bb2285b25d1c0cbb73c124c97eebf6669607ecf247265a2e7e3b020006dffffa7b70aa17bac139d7f39201d49449d0ab7ba5f5794b00a2dec6aff569214b3d9206af0d36b597fd7c2e4c703c93b4f67e724ba811292057beda6ff27795e5fc300c45b416940fa8d09799206701f32559c7b0e9dd4703d794c8b9681bfaab6181ea61ff4a646fed6ec07279145bebd076a87e018d8c22146a235eeb040b48db6018e509fbca96480782de0be465afb20fc08001b7ffff800087fffa80003800018000f8000d (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 52844541376) (instOfNatNat (nat_lit 52844541376))) (@OfNat.ofNat Nat (nat_lit 52894975456) (instOfNatNat (nat_lit 52894975456))) (@OfNat.ofNat Nat (nat_lit 57129739684990881505694023810266963205820903531442857488904092097642634212213459835729683812092867474108538468139428192316891480584940758261578183774918449117069748324147946702019923921729819336889085037755324589153184515906598514973001963886844108067218374679945700144129118767981441001617540053762757185290502136182501059691534325136195485659659385620427656862933816795952299665269360894533240665910651723614769604188615414789531165838046875984434505632483328200214891999303015718341246962617576278073297021935369054608232142447851769154688709986898979066765260775389883750075705915984468477840559648318300874864389796738497974668327661344755953000392826868980802002486147423557985374227932168945070638823991787745197237643550040086994037056280680070131349209474084017543131778619973158628628210327139835995851909507697318055145588170059127716527275762476210046027503853940110201594307211106614596281075900986746669222468165099138936610751157430692180599351824263167870628497421310239944155550160676490681860794562583627214853069819318460790843702167824849270082345344028653837402539514763437977019462450374421867924999558989969300296207212311292653953070020927166664150627817931609076655482713782233501519364687903268423084699421863499624121508924516833070969721781139389472939092889927395706918329733285994762071057737193041344601370635821191410603964344541174046434185246624694071773002981813371085317758069410376326392249446622995480074212603055211119909767243764683987045567941820547149460580624729341741130339747301757081676148136638760692593551190904486743748101079104075028719820216032919172230942625397247758749383908390074345069646762181493105247651153144073863638989366949650360892498972237693594394145820952721035542167380265058740509429101550266959140084560397384433965969673886674091079800499295089818749394548267065736898001944235073705111560904154867866202742390191295456403965962956144943623040345468103705166881895103040692424242474901640836717148389361280675665378022466574066598548209191205267746709336134914003439975926571541009524635683678380471093188149940457743255527703287465538166633304797910163423662090853300379033612893275068670234907064399770785086713917690423189551301631351740432397) (instOfNatNat (nat_lit 57129739684990881505694023810266963205820903531442857488904092097642634212213459835729683812092867474108538468139428192316891480584940758261578183774918449117069748324147946702019923921729819336889085037755324589153184515906598514973001963886844108067218374679945700144129118767981441001617540053762757185290502136182501059691534325136195485659659385620427656862933816795952299665269360894533240665910651723614769604188615414789531165838046875984434505632483328200214891999303015718341246962617576278073297021935369054608232142447851769154688709986898979066765260775389883750075705915984468477840559648318300874864389796738497974668327661344755953000392826868980802002486147423557985374227932168945070638823991787745197237643550040086994037056280680070131349209474084017543131778619973158628628210327139835995851909507697318055145588170059127716527275762476210046027503853940110201594307211106614596281075900986746669222468165099138936610751157430692180599351824263167870628497421310239944155550160676490681860794562583627214853069819318460790843702167824849270082345344028653837402539514763437977019462450374421867924999558989969300296207212311292653953070020927166664150627817931609076655482713782233501519364687903268423084699421863499624121508924516833070969721781139389472939092889927395706918329733285994762071057737193041344601370635821191410603964344541174046434185246624694071773002981813371085317758069410376326392249446622995480074212603055211119909767243764683987045567941820547149460580624729341741130339747301757081676148136638760692593551190904486743748101079104075028719820216032919172230942625397247758749383908390074345069646762181493105247651153144073863638989366949650360892498972237693594394145820952721035542167380265058740509429101550266959140084560397384433965969673886674091079800499295089818749394548267065736898001944235073705111560904154867866202742390191295456403965962956144943623040345468103705166881895103040692424242474901640836717148389361280675665378022466574066598548209191205267746709336134914003439975926571541009524635683678380471093188149940457743255527703287465538166633304797910163423662090853300379033612893275068670234907064399770785086713917690423189551301631351740432397)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece771_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece771_q852_oai
