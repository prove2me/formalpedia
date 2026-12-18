-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece127_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:14.086385+00:00
-- url     : https://prove2.me/submissions/f88a8d47-89b5-4d5d-b9c5-c46a1252b750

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
private theorem piece127_q852_oai : Chunk 3807715752 3808005876 :=
  certify 0x17be3d914975d2590ce280f52cc7bf634fbbd5f4502bfd75b6cefe556a0466ebba90caeb769b54703e5e524226ce68fb7a0196128cf6d6f7ae414301f2acf341b9fe075fa18011af72438b1aba3741025486e084620d7d26ae381005f00bdf3c5aea2d0c09314bccd8a3f674a278e03cd68678f51bfd60343023b91790b4ab833b08205571a8923c6d364c2947012c3e52bbd5104f6a98a01cfad322ec25b2829714015ce17bcf482992ea8604df873f7bdabdef2b8470222831ed1f1519c540a9203355c44c1d399b092a47020c4b3264f237e503f29203cad9b10665d8ec962b240569df9487dbae5f3be8e03b29e9e907b7018029c7039b05c69d1d62c685a18173d969349f389328c71c07990af09b36f48feea2802b1c53e8f7f944f1f45020a09ea3fb7c0584ae292034691d6d3a459afb5a7240913dc8e6acc3471176a48074545d6657a0b864fc08e58b2d17511109d88606a909bd2084c7c45e14701ee4b9b15fdafb08c02920201a0728e3e12fa0504025267b7d3a2d61ac138e022b25948f2e5b30f3f00fa5a3c7bc8dd386d0a3811d3b4b3ef03c214ec068cfc9e707be7b97607a9e5c183cc3317fd4302c528a304dd9f08c2b8a05ebfdf78fddf1c4fd4301df76f92bbab08a007d65815359bb5e7aff4c33d03a2190661c3cf31ef8a380e894de1f8ff14cc7410177aade12fed6f672b2380eebf5e033cd40949151c09b84ac250a3ccb39438e05c1d32cfde8312524452407c4d041592455d57c7d96001ce2eb11a15d1057f47024c1cf4cd48caadf74c6580f498cbbf6c445da12cd2c088782bb63a19dc07e88e04aa1c445965b24b2afd24070731db2370f7821bd6481b33794d4a0a1a6e60d1c086915dbe7631b2d6aea960298b6a134f12bc9c40d240800ea7ffff90fd7b0f198434d175709e0523168e1da1c5c5ec91402e7b40889c20d8b6478e042ad949ea642c586a352407684538231619971462813449e7f33122a202291c08ac6baba7aaf072f62f96048effc4fdd6a56fcbf023d83b1ba1418319f4099a03860926e981d84b6f40a70d0af1dcf30c7b7e04e19276cefc6a7a038e94f024c31cfd38311b935a1814fb6aa0de8b57c7050c0a107ad5787191695e814e23c3f6ce97a383d029c4787ed9d2f4707a04eef5e9a76736c77a40ee70db4f25d01bae75f8cb93c04076b6ea08b7e5c69cb9b969340c41002f4de3d5ddd38dd76538ed55297b140a629814b97c5a540a2396054d4e17bab4f14b8c714b02455ff9870dc687ae7209a062094be8df5eb72af40801fb801117ffe47ffe1800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3807715752) (instOfNatNat (nat_lit 3807715752))) (@OfNat.ofNat Nat (nat_lit 3808005876) (instOfNatNat (nat_lit 3808005876))) (@OfNat.ofNat Nat (nat_lit 86613430149308956095506066844743099388140484691493846270025396453600830321265818290386802135208656379999330632049556828337046689748751985847837143887114728919683404349986921785681559327441185120535787149910463330251947584929616898072355596675345171049590426604046788499088315420959638153503850765034232369718217056591969195840900659674118350349181722498800862971385588827461637964859899372552815874428004451495453969436350550641929996230555340524997587185884287441387018319661659691995888319445433042613910189557433082545426534683445430254534140404971900206659004878269732087466565530645154893464623094378608097675434452370077237425588202718691727684983128962624429836728571473570319770718952538268547063667310646210211715127782582325943457585180330147493746363991604843487354447615194082602616293883550210025337534644948024269154941150740156101535440838057497099827595663913336690251118134187010194780763717437848323221914546193786682130531488317041056883210224318165850125711284516970745462249190036160985977313142428744009127066324070840051798279122044505107644725690615574554692226219436184111966671538302174704727546483590415419975607835178420434591185224881652255726536045084388338504411215651995539006734693658068811450178508910845687152918558928901074485255752975576270468819085338923903449068888636375407032772806692969969488973437138367389058910324559157616598236453470434842722863911097823081916118146497441357292621560180204276752200745066497806845605413883174629648033210881448270192363488572405723614868074649019084825874202130124262487561375587183311302156708236324294609860457055257201793262293399432794455550297457553077286348034172500846105490852386024393886389809576511664658394770812428696314253210126051711332485286813643114639241087789695496443893452572718788514611537842006436033162754736411431347256564601551481513931255306402939032736840058280146446516615839168833617209255755134202611384951435556645279024901983543782813427211011382319894429649972329444656217941002600608782667421522957393734498110084814491840273706630774677280968409585548032646627506691061840538447612715018334071714439226902568067108658999774726697139274391255944322356719333350147251882751141360695382842361636083022352333561228259028560486248847925659609852416963943858176) (instOfNatNat (nat_lit 86613430149308956095506066844743099388140484691493846270025396453600830321265818290386802135208656379999330632049556828337046689748751985847837143887114728919683404349986921785681559327441185120535787149910463330251947584929616898072355596675345171049590426604046788499088315420959638153503850765034232369718217056591969195840900659674118350349181722498800862971385588827461637964859899372552815874428004451495453969436350550641929996230555340524997587185884287441387018319661659691995888319445433042613910189557433082545426534683445430254534140404971900206659004878269732087466565530645154893464623094378608097675434452370077237425588202718691727684983128962624429836728571473570319770718952538268547063667310646210211715127782582325943457585180330147493746363991604843487354447615194082602616293883550210025337534644948024269154941150740156101535440838057497099827595663913336690251118134187010194780763717437848323221914546193786682130531488317041056883210224318165850125711284516970745462249190036160985977313142428744009127066324070840051798279122044505107644725690615574554692226219436184111966671538302174704727546483590415419975607835178420434591185224881652255726536045084388338504411215651995539006734693658068811450178508910845687152918558928901074485255752975576270468819085338923903449068888636375407032772806692969969488973437138367389058910324559157616598236453470434842722863911097823081916118146497441357292621560180204276752200745066497806845605413883174629648033210881448270192363488572405723614868074649019084825874202130124262487561375587183311302156708236324294609860457055257201793262293399432794455550297457553077286348034172500846105490852386024393886389809576511664658394770812428696314253210126051711332485286813643114639241087789695496443893452572718788514611537842006436033162754736411431347256564601551481513931255306402939032736840058280146446516615839168833617209255755134202611384951435556645279024901983543782813427211011382319894429649972329444656217941002600608782667421522957393734498110084814491840273706630774677280968409585548032646627506691061840538447612715018334071714439226902568067108658999774726697139274391255944322356719333350147251882751141360695382842361636083022352333561228259028560486248847925659609852416963943858176)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece127_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece127_q852_oai
