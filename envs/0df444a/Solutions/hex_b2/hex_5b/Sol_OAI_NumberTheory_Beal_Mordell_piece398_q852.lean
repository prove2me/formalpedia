-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece398_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:58.812471+00:00
-- url     : https://prove2.me/submissions/feb430e6-c84b-4828-92ea-2ce57c47a2e4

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
private theorem piece398_q852_oai : Chunk 15212858429 15216452336 :=
  certify 0x7b55fc522faed4ea02292016c19957aa1772fb0c3000b2fade0eef4ec5031e9a01d48bc8b439e2c33d60f605a437967a4258e00a2bb29c1ef577d6f401ced7f7649948a8be5bd1ea80834eb36a499ace8ca032e57bc63a0c953c9a0671c8e40060fdd06bf005da8eba9299e504a623429803a92ec415632b34e8666980d39b006170e181a55b8215329aad6288ee10477601318fd9e02e72e383309e9d56f040076afb3c0a64f6600812fe5322927c208eaf8d30388203065bcdd76c6347573119e670416c502bc36c8bf2bd55a31532410a92227d904662d5008d559747a83a4a5d7d92ce8f98860003dffffe00181ffffefcb0c3a4b7305539189206df77c214df5bb89564701faa29914642f6a4e7279a051c43536c9e8413003ecb01847c6537c84f3bc176e5803a30e3b499563ba1431c04b352340dc221802a08003177d3774326bd7b51c0699d8086f6096bda2a648046e34b228c09813330c007f7e32fc8d0cad47b8e018f27fcb65467f70c7c701c43f41fb35698bee3e3814607ef5d301eca648c50370fe8dc8e63c27f768a03a658a571caa3f72f71402d77321c295bc411ea280559bb9f458fe00b902a7934dca6c5aaedd8039cdf2fcd52ccd9dc100d865d5a781df8e17a07c44644631421795bf038df9577152d8ed2d820430988e8ec374b447040e29041e1a8dad074ace6680598ba9509a0527b2cb1c02704121d2121719c807a4bc049578ac90e4102134f7f3e39007d6df80d07655a849f9bcb352c903dac116e631fba137a0627e059895bc1ebbb035bfa7c1c72f2febbe18110515ca9985446159fc901edcbf4c8257839dd8108d3e5ce6c78ca1070c010d8ddcd5e63536e073a21de268ba8c346c3001ffed6ef60a9b5b806e8008f7fbd795deaa1574c03e481c1d26a2ce6dfe62261ad096937743040c4894647488c7f4dd136681b13c33391df60ac6fc0c1e30e1113eb94352e59606b6f7febf291ac40cc8a7febeec220b39aa481ba718c324d81cb500658e4a599e9a14dff6e581aebc2b5bd4aabbce89d8490712b1ead8600dfffb120f04963ebf00e4086222264ff92147e8faa06883b50b3c3aac3b6d0808ea954c224ba62805b46d46aa65abbaea6dbf4c0b6d4ce74ad90d86e3e0f9acb5794237130c0da7a5c77adb70e6e00d8e62edca6a045c10402da7655c79b76da81ba3b504a212bf21152b2c0374bc6685d5e7c05e804933e43ca97ebad941d33c027303192c0f55b06f397cb504e5a87ad32409a8181332bc295fdf86002e0c210b7087fae400644dbf5893ddb6fc864da60045cf145a96a3904f463897d0cd362e0801173c516a5a8c69b1da6977667273c53920659ec2508a0f106b5c3027b668cd8d54986a030303b6703d4b62c5996cc0c01c7402398d25db1dc56c17200e1691a49008168973725b898508feee981a0f0863156b85b4fcbf1ac163066b4f69dbc67819a799721158c68db80de740cd9b86678a4e2805476a95d2a4a7a2b334f141efa8adf81d1599a78a0f7d456fc039be06dc75213b61c96a9a6061d73028abea35105bdb129a6737a48628171539ba1b69ad8005f7fffe8005f80016800017fffc80002800008000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15212858429) (instOfNatNat (nat_lit 15212858429))) (@OfNat.ofNat Nat (nat_lit 15216452336) (instOfNatNat (nat_lit 15216452336))) (@OfNat.ofNat Nat (nat_lit 386945199900912064928914400448379534626940044378779818047927003559061595806828546694688107679710008309008931119605326350388149291689013162378154710335129976246068102261940938137488672753661424436547834254835318140093643664127971547860971841765793276241824325039262006797080266479580199124495890185460268580641447765362329538127467291235412684439511027290404613428495938530091349151245968051238295964064349587191375372886479340465573003669240761511873514404557200544683294206177920574900969088354179354728550851200097255763606643297702870181149572358064301332164189470735176615452956541061761231131781030382850377065279295494940647690191634416866563916247335438213485666782406126808776099776700939224168010084640072458233390643562827159216336116264269183629328876500265335219606666465647860396146789800360511058865848420903804730769885120853143892484448361756491737315242007499201590753191356910816054125905912739739002343104979556861423392328581492268482058462610890491704866754116086321175316894360454455699681739722088296629996599728755259119030280129665272313423042678760082465694327796419115055407146958539797430714381006762843943927341608692049961599742824032045237947204499288742241273718334346387915268531444175556521494993698551342837302696032884356356419195804457436842135189120309713626206220319362290061122574003493130060006785688111307357094531580661276614764979125312412334978459482619027286018045090644886757702154526473863239946316850955096281607811123338766564911236030119689016005069246707086100716127495740490126950924262274898507817000342521621286979979828020421796334638868239101250420629076276789910304289333561670269710742537855060325167246486717200386772063243278475978039930879779516049746395729167349737886804564574230010495777123687150207737251757223193009598432518107220246158842724688118246826422563240478037080099289552175107650234876576804252462094489146121975320946668958419785367661612251070853629084362337450902258528818319011579616248748033179551632993987884338826870597615547882167954212415656391430335835412694815873136783495926482749707194298604821018651701124551460739463871005354639571494882485781726625852637055328981861611945056350848969361988333462994735259124430270531971603036729067706611131531234604495958017939957613139950815596409772678999138722593481157243802690663486957210389800100477612033360070651749623612436571603952923929207132406267393697278098741235549883925874185243009619793114946059156540007736465281357074076220189207675694522383139204108686074232176280739204650040224448293538883546313340053082563154433346986238181807597060563619060647041431191603321376398139004589061582532345589789331137733530890075216886157243162355982834290231005307286700178467984386183174089437559645907862336283962626053571318382740047921155) (instOfNatNat (nat_lit 386945199900912064928914400448379534626940044378779818047927003559061595806828546694688107679710008309008931119605326350388149291689013162378154710335129976246068102261940938137488672753661424436547834254835318140093643664127971547860971841765793276241824325039262006797080266479580199124495890185460268580641447765362329538127467291235412684439511027290404613428495938530091349151245968051238295964064349587191375372886479340465573003669240761511873514404557200544683294206177920574900969088354179354728550851200097255763606643297702870181149572358064301332164189470735176615452956541061761231131781030382850377065279295494940647690191634416866563916247335438213485666782406126808776099776700939224168010084640072458233390643562827159216336116264269183629328876500265335219606666465647860396146789800360511058865848420903804730769885120853143892484448361756491737315242007499201590753191356910816054125905912739739002343104979556861423392328581492268482058462610890491704866754116086321175316894360454455699681739722088296629996599728755259119030280129665272313423042678760082465694327796419115055407146958539797430714381006762843943927341608692049961599742824032045237947204499288742241273718334346387915268531444175556521494993698551342837302696032884356356419195804457436842135189120309713626206220319362290061122574003493130060006785688111307357094531580661276614764979125312412334978459482619027286018045090644886757702154526473863239946316850955096281607811123338766564911236030119689016005069246707086100716127495740490126950924262274898507817000342521621286979979828020421796334638868239101250420629076276789910304289333561670269710742537855060325167246486717200386772063243278475978039930879779516049746395729167349737886804564574230010495777123687150207737251757223193009598432518107220246158842724688118246826422563240478037080099289552175107650234876576804252462094489146121975320946668958419785367661612251070853629084362337450902258528818319011579616248748033179551632993987884338826870597615547882167954212415656391430335835412694815873136783495926482749707194298604821018651701124551460739463871005354639571494882485781726625852637055328981861611945056350848969361988333462994735259124430270531971603036729067706611131531234604495958017939957613139950815596409772678999138722593481157243802690663486957210389800100477612033360070651749623612436571603952923929207132406267393697278098741235549883925874185243009619793114946059156540007736465281357074076220189207675694522383139204108686074232176280739204650040224448293538883546313340053082563154433346986238181807597060563619060647041431191603321376398139004589061582532345589789331137733530890075216886157243162355982834290231005307286700178467984386183174089437559645907862336283962626053571318382740047921155)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece398_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece398_q852_oai
