-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece180_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:55.921275+00:00
-- url     : https://prove2.me/submissions/a6d753b1-820a-4f7f-abde-9c5684df6543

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
private theorem piece180_q852_oai : Chunk 3819451788 3819541592 :=
  certify 0xc6d4db326f55eb2cead2409dbdae7cae3815308da481902436f623658fae1f1c049ccb1062afff964458e073fbbd2491cd522edd1407817fa88c35857c6a08181e06747557eee99ec5014b8c63b573c06420f8a0656e4cf8418883370264414ec2c901c568e8a04c73024a7aca1d4ec430234d4e744cf0bee7fe8a033247437b2dd9104f430251cb8f979b400f57a180b5e918e4c4c93f19c1011c03402de77a2aa914d9a01d20fcecbd33ca803f018a1e2556e35c0365aa380fa97f9831dfaed2f39d2c031315e45123dddc66379603ca3f8b7118946da7bbcb01d114cb9675c34f3ae6920248948e8f60a9c593f0229435136bfcbef5ca6a580868c1a4e342c76cec07e3daa734f110119a2e481aad426f6d48f94abdcc90353d46800f3e550116a920319069dc27881b950334b03f87f17d0522a6bfc0a38065759dd62e8f76f3d00f95ea48d7227f8907a381a018edb7882e14dc01aa2d8ebdc3a02d2d28e037aacc7fb99aada8b430208edb3cbf1400f0b7492036b1d9164ddf9dc9aac700c5a8490a68e2f81e7a380c432161e9e3a1b13d010546dacb64b369ef8a3816cc2bd3d3f2c14dc0b5c3bd9259f2e4d5cc8e026dfcad26d703fba82c701c3622a07e0a21445e8a047bdde8539e4f7327514060de51ac725a523b386041b009fd35e02f01a1d661af9c9d31f12180519935eba4f8c8a060aab5501e38b89df46756571fbb45e4c8f8304a76d5140793709d5647baa6da860370822597af1e041e7140474459475d542e34551e68106b222d9e2830a20fc5021edd0c2e96e5303900ca780dda351d5c8ea8e0941009b62c9b70398fe9d9276a20316b736b39f28c3ce6ca5abec70cecd03e69603a2c71db74b4cf25d04035d04fbbfc5a31fc14a67eae067f4a9fbb5b7d32fba1fde1e1d197c0d058a0349aeddf3361e0bd5c3019b0fe3b734abd1478379a02acb66545db13e37bf00e039d125d6e527c651a580e3d87ca7936c599941029a96de94bb469ce1e292067a7e256c95300793f00714ddc43ea120d6369920342a72862484474570401ca9f9720676e0a51e605aa804293a986a014acbbc34a22a269a09c03d8a480b09d7f6d3f508cdefc03c3cbfa2f94eae1b769166a80e5a1c3e0dc09034e8cfc218acc537e6ccda38027bf1e7d6ca5c5cec0e9855afcea5308f60a280da4c480ea2ee7953d014ae50e70d29696dc38a036dbb754d0376ad83f008cbeb88e443edd45b23806dcc85c1098b1ceec07bb80ac14c258323e5a4812884c84f8f6e32cec03d0c4ea838d6201420ae2a602f836ef3da93532e1a6db21dffb04d267a0502de8d3a179518cf40374be0b6d756f272318e9e01707e85c60b04c3896838f877840e935ab8e01b77a81bb7f2ff3bb014180a0c0898d49066044fce6a8600ae9faef5e8b186090c4bd57037e0b62116e61e69d7e703cf8c4d1e950151450142abf1b563b59981ba6a486f7bbbd1819912c05ee67748363d7d7b862807d6ebf0e3f597b72b4dbdcb6c09c1ca2a6cf6ec6e75f9cf75f76fac65d02676a2d30120d31f2193a576c82a92236822caa80cfccd020c809ee0d9539ddea8a011d1ed9bc8cd82f7d022b440a628d7b653fbf95c7e580f3002b312313f46490203ee9de8c7a561a688453fa2f52375974300e400d778dce48eaaa645a2b206fbc90fd0a86164e3e8012c8000d8000a80008800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3819451788) (instOfNatNat (nat_lit 3819451788))) (@OfNat.ofNat Nat (nat_lit 3819541592) (instOfNatNat (nat_lit 3819541592))) (@OfNat.ofNat Nat (nat_lit 9642789012543428875462670895217646285848146341328301164180263641363651534113003635874275475827693378502783162923979707995216388767409398337048189928163311806956275315136496112899230179354670967076812632806495600213324058996208271874272351163165213339588120643369346749778437860921246089358323475938764277757023655537591946017075145644562011912286286946451739757189121316574925777493246655528950212674309444353107822044415006283679840738492551455952511292967515218076050995707316106288076428699269991661368814067425247620615310520607927466838356272333083197628359623032836230129889477335283500810040989529466079562488191420041156856703586550698920818825638202450033118812004309156522555603564707265480526653888766637888631007220632855046010799023464339622606080760227512570119647534308374425070377134829883330851651130578884449708302850287549090136511851571161178059860393327910581058940641840159126260260014986068469720269901208144547583046649355204278663519322857659076670003790739873972156077839624126425017347279439374893586672014922770110593247180400033833466372116078875243051507315511105955119635606418445555623339302378063494100132661753089979885273314216592007867142648778117922083472305106633670758494283058482371322265519149942671427164860682769831640637830516074059153619838693590897872260142866955881863458033884168211329681994996903636687102913959823300796397903938991689217742370251947996465266386574378373066779807644107499966384731764577642370276846089165588120937525402070139705604356644575985184165012165639292778483232569700244514938260940610481658794310606290517014681388669274085801901327558070391410973222832810395691572770535786189753741460353255286763683531001204838738027262751791099705891356239877608115454248989684510265417220682453491284181176991671694521567942833714526167191107628449782882781741492632010557860709672641412528496562094673841475395346111178862710415700440606792924124024335722146026719053096843100789456220436498615070609247466933020077592490861469874976709675864691357114499611108617818547913318136018377082016987762004138855379717239156703391867706359110688418279975551467155504036919344986260327727016220240976047924549337230001268626444676764838293406290350410389556635809770837855413095451569784675667537930489835310127358956811570338975483828087027765134973691594712713644004215799855669487503454270810548041741167698680169394706924627557085708043515555802101016717381336628441790265534043839996438109861691383161165749257617059093379486349914343723677742463228095766158871812413137500786068665478215816257988834426741820270114188177761090031762118952878102229709363746510925553372171094317341504216996799697507238367653039117775898696147532693288447043616834349537597035856610961047696218901202754883112018628640160880901782621584728234121451770033222852980570446936504649027219344371702634041606549058782560634221484536253150561879889040100891051936147756060879113736661899328192763290505976479744) (instOfNatNat (nat_lit 9642789012543428875462670895217646285848146341328301164180263641363651534113003635874275475827693378502783162923979707995216388767409398337048189928163311806956275315136496112899230179354670967076812632806495600213324058996208271874272351163165213339588120643369346749778437860921246089358323475938764277757023655537591946017075145644562011912286286946451739757189121316574925777493246655528950212674309444353107822044415006283679840738492551455952511292967515218076050995707316106288076428699269991661368814067425247620615310520607927466838356272333083197628359623032836230129889477335283500810040989529466079562488191420041156856703586550698920818825638202450033118812004309156522555603564707265480526653888766637888631007220632855046010799023464339622606080760227512570119647534308374425070377134829883330851651130578884449708302850287549090136511851571161178059860393327910581058940641840159126260260014986068469720269901208144547583046649355204278663519322857659076670003790739873972156077839624126425017347279439374893586672014922770110593247180400033833466372116078875243051507315511105955119635606418445555623339302378063494100132661753089979885273314216592007867142648778117922083472305106633670758494283058482371322265519149942671427164860682769831640637830516074059153619838693590897872260142866955881863458033884168211329681994996903636687102913959823300796397903938991689217742370251947996465266386574378373066779807644107499966384731764577642370276846089165588120937525402070139705604356644575985184165012165639292778483232569700244514938260940610481658794310606290517014681388669274085801901327558070391410973222832810395691572770535786189753741460353255286763683531001204838738027262751791099705891356239877608115454248989684510265417220682453491284181176991671694521567942833714526167191107628449782882781741492632010557860709672641412528496562094673841475395346111178862710415700440606792924124024335722146026719053096843100789456220436498615070609247466933020077592490861469874976709675864691357114499611108617818547913318136018377082016987762004138855379717239156703391867706359110688418279975551467155504036919344986260327727016220240976047924549337230001268626444676764838293406290350410389556635809770837855413095451569784675667537930489835310127358956811570338975483828087027765134973691594712713644004215799855669487503454270810548041741167698680169394706924627557085708043515555802101016717381336628441790265534043839996438109861691383161165749257617059093379486349914343723677742463228095766158871812413137500786068665478215816257988834426741820270114188177761090031762118952878102229709363746510925553372171094317341504216996799697507238367653039117775898696147532693288447043616834349537597035856610961047696218901202754883112018628640160880901782621584728234121451770033222852980570446936504649027219344371702634041606549058782560634221484536253150561879889040100891051936147756060879113736661899328192763290505976479744)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece180_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece180_q852_oai
