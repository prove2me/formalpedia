-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece353_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:43.43249+00:00
-- url     : https://prove2.me/submissions/2a003bc7-d4bb-4287-a30d-4b0196de3772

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
private theorem piece353_q852_oai : Chunk 11594966660 11597544616 :=
  certify 0xdb67cbd234de03c032c7031bfcf42038731db81c9f301dc363d206efc08e1d6c73931edb517e043377e873a503a360c30321c7f95ca9af9801f81826c787b6408b0cfa11c0a2fb975cb745ce715a28132ccff80e018c79764501c6e287196b546d1542381e08a272be5a377914103b591063f9836b286be38044d24a07034e01a9c5c9014b772520e1e244e261810180c19c7dafa9648e72c0ce487953b9b282adbbe48176a5925ae332dc37ec502ccaf97f858775cb0d8a018448ba0c6cc2e660c5cb0200119fff5a5a0a2f2c3df194bc7d2581bdefc3ec182fa7e336d2c0aae3273ff75236d7c2096048bb7e45aeb3b09e68b240ce5a46d0d741d5292e281b08cc28df32992f8da4901fc9d9d9c6c348e493a3819ee8f0aefbd2895a48490326e49bbd012e1dde18a0679852b72bae11682430398efa62d4cff7ff1f8005dd43176707082241037c4cdae306bc86a02e267a7834da78c63040dd077bff3bfa819c7e012588c729c6baddcec302de94846b0466fb128205dc1e165bfac746dd931340c83c0f3279f3aae3978e05f5655f4ad06130cd8fcb032d739900fdac58e18925818303b97dd5f57cc99904d0352770c2a85049d608206427f4512cc08b9f4c3034f436ec7eb80fc4c8205601b75eacb235b43040319d130f5dac12e87e068302c7389a6bc356a10928a075fd9e79709ba97de4301d56cb89bafaa2615f8150b3c75961b9779a44503a20bfe05317566b00e38101c0c8bd66ee1c6a64503062eb363740210f70c9206002a954bd119704991240942b841cbf4ec787622806282147b72258baa35c903b41611e775394fe67238121afc2655836e3eb724902dc35b5073abf7c53de3811da32747343c3aebe11c0a32e41405c414798476480f6652d02ddae2d8d3692c05d5299847d6b1b9e4ae4806b4802a257b232d9845033355b5db7912aa588e258103e56b7e743158c82572c07df0102d4ed9f54dfb248140892378b4581e9b611c0c090e1dc3b8f4021586481cd30846660b388c76dc900f8cacf32def2089cd3258084e83caf1a141e49a7c9032afac3c3747069ac2180076ecc94f1688f113d49031750b88b458023c321810010cfffa9eecc8540b96bb534fc50142b570faf1fd2031c8a02f7f37ac3190b5896c3028f7b44049cc02f202e29a065e033f9997378c4bf028c6c970f694842d08201a53e7745e2ae062bf00a0295cd3f35a84a882065201d365349afdd6f1406c0d339c3468fd609e28135d2ad4218f34ea2c9c90284976bf69437584cc39201f2110d9493e19cebfc703b701faeaf8f307000c920391f5fa75fccba31d03240a0c40b805c1eff02256480b47c81816ebdf9ac7c5033d48e717f8581d2ce18100114fffcd375ec4beec4036623912c0d0bc4f4df41a91ff3489603fae9541ae0c79744392408008e800837ffed7ffe880003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11594966660) (instOfNatNat (nat_lit 11594966660))) (@OfNat.ofNat Nat (nat_lit 11597544616) (instOfNatNat (nat_lit 11597544616))) (@OfNat.ofNat Nat (nat_lit 333557946132801132695928868537204157730745895827071927114502726166449920802608299695767246400483723271179846125882992181882313516571284268503800817396420711285920792917236866444036106050180521302675770138129252231902964049982864268050538874662151614136092506031372841013570729072111475028869784665038070425618580303102010910447571307261332368466825805322058367088418538102519304364619935425052288484308525782585345806941288782233838183437216680737166838902354171547227363068300041538295477588795369262780793467063844586503700672939065272472850667535246877657886571480399077739157917153933835764851029674961111491975939028530928023979581545611152331735343264758191084517255958077690943831896545565376351051385307303204478529065023810085757623654326671377652983310569652181739796767353564637310152536563803062051769508449506417989424331836715180925314910003460647593353675541151170612325484429435694553304552718188433498791784617166381643571561029640936470453011975705945810338697662924293299454873839245343283770426706807525273415157804334376487235501376884757293832365251332190292258310441682386819054071867535705342185475757027125493782961857994975554605443495798729976445422908459698366738998315621739674594861749640521821072407480859664300589443817385811435142757676077836035999801807802369776039436872814277524181467757249886130973588734392464503933624630555134367881347877989541494924123070772356973801899637302868912850152226084036379755880424410952719742142653391495902006995126085977984581655517462445738297951206531753991455000631166605797034714826850970600909079527711596855776703238538544440854305968862580920344821158658244088256062630316008491061711798085201951382284560213471961542549547812108169696977744712222590341302465584093142863223522831812381364754842685361732444289408106255023248947779556593134672177985316212977339804757732964046056204249044852614022518197430277443263998568755520355793372027696632221297386594124058492477247533498394720064239333321417709043073146208562910040006344168300106301198640549692798162825649251720508879189170788791830634293342334120084346980001392836872387610720485603865288349208187381746124299810436346313718664570040594860801442939620714629133520205959365557109217148517349255261175213931345115370851075181842872376812925126168618706118176246926561049773982581619765161506355392180016617729516207983181237852544252982199267163690879122872474098023406976641260446881790791422338236999458200004331530494103845303637925760065138774934807494460052307471499266) (instOfNatNat (nat_lit 333557946132801132695928868537204157730745895827071927114502726166449920802608299695767246400483723271179846125882992181882313516571284268503800817396420711285920792917236866444036106050180521302675770138129252231902964049982864268050538874662151614136092506031372841013570729072111475028869784665038070425618580303102010910447571307261332368466825805322058367088418538102519304364619935425052288484308525782585345806941288782233838183437216680737166838902354171547227363068300041538295477588795369262780793467063844586503700672939065272472850667535246877657886571480399077739157917153933835764851029674961111491975939028530928023979581545611152331735343264758191084517255958077690943831896545565376351051385307303204478529065023810085757623654326671377652983310569652181739796767353564637310152536563803062051769508449506417989424331836715180925314910003460647593353675541151170612325484429435694553304552718188433498791784617166381643571561029640936470453011975705945810338697662924293299454873839245343283770426706807525273415157804334376487235501376884757293832365251332190292258310441682386819054071867535705342185475757027125493782961857994975554605443495798729976445422908459698366738998315621739674594861749640521821072407480859664300589443817385811435142757676077836035999801807802369776039436872814277524181467757249886130973588734392464503933624630555134367881347877989541494924123070772356973801899637302868912850152226084036379755880424410952719742142653391495902006995126085977984581655517462445738297951206531753991455000631166605797034714826850970600909079527711596855776703238538544440854305968862580920344821158658244088256062630316008491061711798085201951382284560213471961542549547812108169696977744712222590341302465584093142863223522831812381364754842685361732444289408106255023248947779556593134672177985316212977339804757732964046056204249044852614022518197430277443263998568755520355793372027696632221297386594124058492477247533498394720064239333321417709043073146208562910040006344168300106301198640549692798162825649251720508879189170788791830634293342334120084346980001392836872387610720485603865288349208187381746124299810436346313718664570040594860801442939620714629133520205959365557109217148517349255261175213931345115370851075181842872376812925126168618706118176246926561049773982581619765161506355392180016617729516207983181237852544252982199267163690879122872474098023406976641260446881790791422338236999458200004331530494103845303637925760065138774934807494460052307471499266)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece353_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece353_q852_oai
