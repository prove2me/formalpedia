-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece460_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:41:20.290483+00:00
-- url     : https://prove2.me/submissions/f3d9a63c-75de-4743-807e-e8e2ed2e32fc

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
private theorem piece460_q852_oai : Chunk 19108176688 19115561480 :=
  certify 0x1dd2d3212d71ba7116080106d0513d7453fce69b2c0cf50cbfefed4730002cffffed878f6cef88ce82ff44902b5065a7a29a0c3bfdd658194fb0c6f3fbfd4480d4900f917968133d68d03102581a24adc93b8723c30111c09753fc931e30f7c65c8e03de7cbe800382f03002001df9d08e90b88a052facec7f20f11a29040c9f14105121097ede8116c4977b08e6b742fc0ee8566ea9eb2b621ff248038466a51eef1b23901ef41680f961d75b8820380b73d8ecca12573e4700b26ff3e7160bf43ba18081b8221cf45bebb1e8f2c0d287802a41d1355c7d451bac05353889d0611c0301522e31cb5992fece5c2a818cf3c795e0ca0cbb06ea8581d0a5f6f6d48e003feaf33befdbfb67e51944068986df6445b90271010b8cc6a1f3932400d682d3521faf00442280c0c0e9658a7fc5bc745c7cc0c0d9f5ee3e04955ae9b81c68355a05408779340eb55e0053427d957601f169fe6843d6ab82816cf03c0604ce4bfb761c12754e71b10e849fb69934061a39b8661706082c86000514ceed9be389cd7e089540d57bcfe238dbd1a74078bd4c31ddeeacca64902c7b91ddc73156300098ffffc5087e946fa39f475c172c00dac06205186d1111199604f94d385a6907407eeb240937884ea5d2df9eb848e057b697969a4a208a9f140a4a291e4312b1180e6280942f83ae5d1df70430c00a2a5ce57c0bf35b7e01659e598ca2b7ee107b240fb9c6c34b9f231276022a533258cc530f47d954f01e14d13f5cb2a9671f36943e42e968563c8f14048c3edc9cbded9bf608003f6da63605c371fb4503218b5fda21a3ac37a006e2a283cfbe1a83c9f0f440cac119c40758665b08a06a714488b103bb140744c44bb00047591e80110c06e99bda1d72136cd03fec2ac0f5d36500096ffff9d91377d77c111e7dce490099b9ec1d4718c3682180bf513e05626b571b5c50289af934ef295efdce180ceef93f79b3393604102baa2475088e53a37bce581cfe12188d5d98e8ec0dada15af4a061ae288601e999203f999904fc071d1540fb2c7a1acd93886de992aacd7e8377b7624303465866cf38d66c2bbd97d2b267585c25a521ee51933acac55cd406e2fcc9dbe8c11298071d3fe6e8632cf3841e8221daaaba169233504ddf3e38d3bbaaa2175593715c8ff9d12c8e0505c7e7dc892e8004a7fffbff9a8d0bfa3f5a8034a481288345c8cdaac1297bd2c0968cba84b45db844ade48185e46ed19a707245c100e495602174812a798203b73bd0ce68a1901904072d861defaf5bdebcc8e04d6af18a39c83c84cd14036c6b45057e05a447ddfe881286817fdef06e538fe84ea6661d0ec014fb8a0415015333b016d6bb00b3d65205779d2ec98833a201869d3ff33042edf5835e228e02d730e8592046059503ef0f3a12f40cd16793eb322ae75e1d388fa3b01ed54c584663858b35aaf9e0e09c6229e069fdaea557eaace00125fffe8caea2b3a0e0071314638058f20094ae15382810c08004880041800017fffa80003800018000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19108176688) (instOfNatNat (nat_lit 19108176688))) (@OfNat.ofNat Nat (nat_lit 19115561480) (instOfNatNat (nat_lit 19115561480))) (@OfNat.ofNat Nat (nat_lit 479558056884188683256075966266111092647933043824725070159475745362216545171779233535614243816195093630388010005962325717067306253670743282688554901122336512555544804171881948046002031175860298553947048884148250796812895786654007240799361434060345849586179577209138179946864511485368002207050280351921162237083775705563561083885693973377527825755025613837038258838979793277374932699198982819550466381215989349484609381952574972292166268703793892323466385419165252761259481136336612846334941569266733173161753641778510545569805338149967920062084845208004027963872396833352723401671106617094357098233822948411332813173873469172583789895476112374661898318224698979510963360762410016158412726734481393806025345864924639760216612824440726929590849537198848287825626931945094980030880224527988628568337689684536089270491994803845220227356543216210662463225021683771747591395501497650744597495846236013108923625850527255864797029140066336172495724640978335230992312784218583934685991180432143775594556984406675093534715361483392653077519364432563065027107306785466761699015543107619808977888740400634523902490323407510372699584138823074085112221515810685937927179997495759145480402826700308070618425148378280118710013557130349734924090561154231537193125916347019052562135141413016619070656777341129837229940984114802440165443747575379086798101860896088197217745209534086705047114791598975737644777032276318389618202253625253963547686775207889276970420172633394499685409822202804026789821320947642180067710276924996769329780579211713178232596546885077570871692498204590976160036852202929733212129956806294336127283541781462819329512714992839987395485241103714697475647974127662540525774620422902746653009713976188722963572697165627580031219841141317166944698212678690892943584542488233550485494824013283087562621097531807661820985730696077969946555463323783746655650594694277432950530305886015059885161951692138666061430087748816377723474295054058026154473140265413419263665321698978293875553190687174769206304080775486149136546174742783586371211230765957014868535930897832413364275327905375881463964331382396258802767891890923592115320306756281153386543853788855918749947712782792394955529377489831281771564588730418295166283347281929763528270726135055191704179327925184651381515897130570893801013223101654765676180764807259409366873674689135667088950046252575723795467859524510637598298087438122620507253583342579668741032744392242243926374598398960848257884547194817870856707570927643387543142202805811315413455694878857780271106509769603642574653474716517544618631628606666980141823188674145574282977071774486431007890791810589187759407108) (instOfNatNat (nat_lit 479558056884188683256075966266111092647933043824725070159475745362216545171779233535614243816195093630388010005962325717067306253670743282688554901122336512555544804171881948046002031175860298553947048884148250796812895786654007240799361434060345849586179577209138179946864511485368002207050280351921162237083775705563561083885693973377527825755025613837038258838979793277374932699198982819550466381215989349484609381952574972292166268703793892323466385419165252761259481136336612846334941569266733173161753641778510545569805338149967920062084845208004027963872396833352723401671106617094357098233822948411332813173873469172583789895476112374661898318224698979510963360762410016158412726734481393806025345864924639760216612824440726929590849537198848287825626931945094980030880224527988628568337689684536089270491994803845220227356543216210662463225021683771747591395501497650744597495846236013108923625850527255864797029140066336172495724640978335230992312784218583934685991180432143775594556984406675093534715361483392653077519364432563065027107306785466761699015543107619808977888740400634523902490323407510372699584138823074085112221515810685937927179997495759145480402826700308070618425148378280118710013557130349734924090561154231537193125916347019052562135141413016619070656777341129837229940984114802440165443747575379086798101860896088197217745209534086705047114791598975737644777032276318389618202253625253963547686775207889276970420172633394499685409822202804026789821320947642180067710276924996769329780579211713178232596546885077570871692498204590976160036852202929733212129956806294336127283541781462819329512714992839987395485241103714697475647974127662540525774620422902746653009713976188722963572697165627580031219841141317166944698212678690892943584542488233550485494824013283087562621097531807661820985730696077969946555463323783746655650594694277432950530305886015059885161951692138666061430087748816377723474295054058026154473140265413419263665321698978293875553190687174769206304080775486149136546174742783586371211230765957014868535930897832413364275327905375881463964331382396258802767891890923592115320306756281153386543853788855918749947712782792394955529377489831281771564588730418295166283347281929763528270726135055191704179327925184651381515897130570893801013223101654765676180764807259409366873674689135667088950046252575723795467859524510637598298087438122620507253583342579668741032744392242243926374598398960848257884547194817870856707570927643387543142202805811315413455694878857780271106509769603642574653474716517544618631628606666980141823188674145574282977071774486431007890791810589187759407108)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece460_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece460_q852_oai
