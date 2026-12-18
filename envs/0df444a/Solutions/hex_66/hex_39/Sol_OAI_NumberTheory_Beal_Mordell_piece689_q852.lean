-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece689_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:59.408386+00:00
-- url     : https://prove2.me/submissions/d6e21b26-128a-4387-880e-19662547b7d5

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
private theorem piece689_q852_oai : Chunk 38874574496 38910455328 :=
  certify 0x18000a80001800267fffec3e090cc11da18b5736481a7f6e61f67891d7883c90147104977b83959d95e3800263366464c9b61825c903df5e2b6a25abfef4618057419ab8dfbbafbde71c08afbf5dd5719b4ec7628018edfa5e960618aa0c500ad7d78ea3ff0dcec61807dbc0efe18b1073fc100ac57937c7d063f4b820630d8cfd0826b11bb01f516525df4d088b6d8f9a02a2af52356e76af6f4c700046bedcfa5f5cf7f2565819277ff7c0cc22dcefc00c7a5a97c138a585ce281223a65c95f5bf12e30c0586084d40c4c0e5c8071b9fb2ae0beb19341c90049216440e45c65720775772cca16ca6a79b14032516d83782b5330feb709ae0106958640e19f10baf8c4737e69e84a904ca0267818b8f537276eb63cac100379c6c4a8a173fc096381df3b38e3720c27b901194a022a7a106edda4fe7807f4386952589ab4ee00091ffff200085fffe4afaa2b73b3de10bde6920084cce875ef1d459895cb000d5b25dc2a0460ac7692062ef1c6668ef6cc0f430053d98d6b582b7c6f76381a4a5056d05827eafac500563cdb843c8677476181bdf17a4832ca3a50a0b2c05640e08c6c032adc807b0ec136afb278ad9f1c0292358ee58f8f4f7604000fbfffb4000ebfffa35b8d5a15bb78c504ff240f6509207e6633c55ef8e0658ff077b0ff27f3edc700fe8f4b0d07309a0f82018c1bee190478f7b46c700f72e7d59e44c16a003c7b5066cb4c596157cb013e7dba14b6bbc1d7a0646f376109864a7428b2403bf43e67ea3da29f6159604000dbfff8c000d3fff76009595e722059acfb140c37aec074714c7caad648069c7b7b92ede86a4171c0d25bef5530486347ff6481a16fbef0b9b848ae6c50244b8d7a8569ac39038a074b32908133d6eba2b14033d2ce0d132f44dc81d42c00aca16b80cbf0c03fc0c8bc8a39bdf7606df022c08860af0142b467ba8e76234b61808999ae13ddfe847a70c031aeacb789157ac07e01873b3d6372b6ce6b040800187ffec800177ffe93b748edacb2829831ed96003119d0318b7825960724034b4d3da905e022718606455da1ee0e04c189f140d7c53b20427b7a36d6281596eea52dcba0b9ac100dd4a71f4480cc6a58206c6563e323ddedf2bb1405b1cd0b2d2b937606e280b13c221bd1a08dc5271c0e39b03694420f382f62810002cfffcd0002afffc7f7f8596d32e939e906f2c08001580011800077fff98000a800088000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 38874574496) (instOfNatNat (nat_lit 38874574496))) (@OfNat.ofNat Nat (nat_lit 38910455328) (instOfNatNat (nat_lit 38910455328))) (@OfNat.ofNat Nat (nat_lit 6847051556678048594349946105712121635905647999018038826507561069962668774892519322859876677228861703134992807601591679853971605780578203542728458851702458748909730881306034043407853350696942572692588764302874376741359418464657311352507030979097611475675553586419540911414833984841519139429154556540238099679879602745648180916630503445317767031623839253151969809268057552594878671546149452320337622060440188256859420381120731781267652866989608175005589243734565870233532860020299241589975300048800199992054200172722445690938272603436332650056953744728869591331158082643335651909756278032917558454289544078250392424096098621385959793645369096254340118298910851574100133362392542671689633843582113899176689140609564059201004989629127452566589170356969811979614630106479209624179251858207828238698939476749161370380886996192558567456859480007584782555750419980379538592594188772848364530127850697519014417488952577463163081668940189474959360120489601337804902737967675800422141771646024234671774094603005506549864379773437957200223204254601068145610310305228686762409856508961909631481601862150483751391020947823049794950416692414678529764509848931306551968296960150709483021740949266938723407191383573253406100469275143410730077898416843074131626879526805488696781816781724847685456123534412643719151379784948273514698003773619890052957428422877245369500431641516059471788297390269070352740018735981391090420497635850438403564692302258794982331278287555733485156372702134855644745420671748052079206463075103118337039796276184538185175186142812508174772247350375455548406380397156878355137366583268386442063808584799213060409962703469960908395928122583595434264691957725679210070597373099793957257823297563882702824485603561679907586340614143008808061726113451288878127279367010899018232552556152582343161345779192333407620019556156500977459663572901759787425255248608287914202551255420956204808626971650572392822390819708319965585485635924643019762505067832531283416751516902608807792295740766812241300017697971959608939467484664517024173627887822997026166025053503115800628744501248167743752678560313006527044237254110740489) (instOfNatNat (nat_lit 6847051556678048594349946105712121635905647999018038826507561069962668774892519322859876677228861703134992807601591679853971605780578203542728458851702458748909730881306034043407853350696942572692588764302874376741359418464657311352507030979097611475675553586419540911414833984841519139429154556540238099679879602745648180916630503445317767031623839253151969809268057552594878671546149452320337622060440188256859420381120731781267652866989608175005589243734565870233532860020299241589975300048800199992054200172722445690938272603436332650056953744728869591331158082643335651909756278032917558454289544078250392424096098621385959793645369096254340118298910851574100133362392542671689633843582113899176689140609564059201004989629127452566589170356969811979614630106479209624179251858207828238698939476749161370380886996192558567456859480007584782555750419980379538592594188772848364530127850697519014417488952577463163081668940189474959360120489601337804902737967675800422141771646024234671774094603005506549864379773437957200223204254601068145610310305228686762409856508961909631481601862150483751391020947823049794950416692414678529764509848931306551968296960150709483021740949266938723407191383573253406100469275143410730077898416843074131626879526805488696781816781724847685456123534412643719151379784948273514698003773619890052957428422877245369500431641516059471788297390269070352740018735981391090420497635850438403564692302258794982331278287555733485156372702134855644745420671748052079206463075103118337039796276184538185175186142812508174772247350375455548406380397156878355137366583268386442063808584799213060409962703469960908395928122583595434264691957725679210070597373099793957257823297563882702824485603561679907586340614143008808061726113451288878127279367010899018232552556152582343161345779192333407620019556156500977459663572901759787425255248608287914202551255420956204808626971650572392822390819708319965585485635924643019762505067832531283416751516902608807792295740766812241300017697971959608939467484664517024173627887822997026166025053503115800628744501248167743752678560313006527044237254110740489)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece689_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece689_q852_oai
