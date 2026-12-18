-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece139_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:29.072725+00:00
-- url     : https://prove2.me/submissions/e0e2a375-f3b1-4819-9be9-de47fe59cf68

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
private theorem piece139_q852_oai : Chunk 3811027324 3811145144 :=
  certify 0x16d52dbe42728176d406481688d4c30d86f4d3ea31c07fe10d09b8a275574a281323d00b33894de60c7c902299a0dbd35e2abb7369204466b5846c37219d22c700e289439e994ff20e8206920af330be6a0a4704099a0f08f7b78d2f4e8604517e2789458471a9dc70250f85ad7d513f598e8a03b8e236069ed11736f1405a450a67fa996884a860401f4621a5011884b040e5e6d1f1d1fb85dba0814ea00954ffec7f7b10c0fabdf18f313337a7604723189778fb1be3b040889f8600dbac1a1f1a8e0586c7c9716cbc7b3b02914e142f9e823c74fd29a04e57cdf96af9bd17d0408f5641cdda25429972b9604b363a770c07fa43b020e08f9b7300168dc1a9204e9b3458cc67f7953f02907a96cb35aeeadedd9204eea2f97c65345c6f40af1be3a67ebdcac3828e033b5d01fab7ed66d408cf957021d24f4339f883e71fed7b06f57eb0034a14301b6370f05bbe8e5bfba4c76b814ac6086da3ac264ebda92e8fd487a0e41b792960624ef5be5e38ee7850406aaff5aa236f12b77b336a605cca545df3be34d3e92e481061f8a2399948e049d76ad9608f5567d0406e5b41f4a37368d429504aa81497bbda126e01b4e718b8d2e87ee2ea5b56a9a04da51451ced083513f01b6a52922e830d9ff4a38176beb57e8c3c954ebd6da94a48ba0c367fd28e0325affbf2154b35a04b36ab9e9f1c89bf69604f608840fc286c9dd3470274805e2bd3b638166aa5f04afb51c1e75c02f2b90e85b1deb59dfc55e6bdea8c0ef52feaa04fdaa60396f530d3afa7a8492b70f6556ccefa1caba25f034e01834e3468da9d953e9390ff40ca10f069a055fd173e4132532daba1195fbf16a072728ab05d21dd437fa4879a0bc564bcf1d89aba18164ad2cc5004aadd11e281b5439afc64639604b564b5d59a439f61c302abfcdc1fa61ee3720501ead0983d3aeed779ccf49f45f0a7040260053d274b7316ddbbfe6235a47e5144095b151a5d940565ad5e0e0c43b8d235fda34b0298b7e865b72d69b814984e97d93bc6e799461355987778344bfb36692b90d3b3e0e2468afa231f1897953032fd99abf56e661d78303c181e0c0d695a8f6b2d872c3854a6814700e2bb411be0d4fc0982c0509e3be2b20dcc86feb6d9dd9a104cc8a41000e99b2747ad7c3a5ca844b29a9818b50e9f30a403cdbdc1150ed8fb1945562e28141dce0dcf6b60c5133a5f1b6ee762ee52d8bd471a8c23ff6377e88a8be6921b3088667adb022725bcf6d862c771fd55c391b7b80b7ce15140b82d806623906ed07603187a86c7f5a36156d2a9e668703ac814bb798ffd3c2b34ff2ac15856b7ee348ff63811269258f8e5bea8ec08d1294d29e84892433e481602e34f7635ceb3bd0282b0712338acfe8c52a580bbf0a00cb26c45cec0affd718bbbde39e7028e06af67e7d7a40b984f407a33dcdd3e218e93168e044c52427ea8517bcf404af08ccaf961d1863a280c03d706acde4551bd01917cfbebb5366909a181fd7e58209499bcdc0801608004d7ffee7ffec800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3811027324) (instOfNatNat (nat_lit 3811027324))) (@OfNat.ofNat Nat (nat_lit 3811145144) (instOfNatNat (nat_lit 3811145144))) (@OfNat.ofNat Nat (nat_lit 1733802401766565325345277620394679852347766239815315622572964679782668032714054585861255044021864873742037333598276592433467291310843961490644624765077505207965513264131347850191741470284119793957630075994413969256938453195633497016887271445416336817781642745004440536586527898488727456580818927681852921351711325312696812598455712572234286426681967942913252109139148053336500476471750541527486018009734727949628103741254635092619708783912616649140554633737059494881925511187582385006064697590053010082605665395807256439074638832012317504389357989067105943940651813825291174047439419908595445526169556262413980716960493182666424153703822578361470906722054194695208807099782541727536554406578589367111872634508629397459420021763079837662286813203481464706562634989376651378567066118995939488368088363208131111168547280311598351786823707335867892583411243164201665858953012171694770436330916530031687134135431025350536527233081253038514769485377024269706424303609422705957764954268665804988982195082182148896598717522818224014711482279164195519206231702053247136684680321713099088796932393551304171893384092176422938334759058996214506004841175363928604831375935813959000134027386381905331354483447807508711533260603308950336787255809513860306073799312381772865185095768920864033538376006728569860105578223495363654888859050721177333283365093959152121257251771881413512827844597642862977374613122011300386260298183727450760639439652970993198103076359831792314060816300595350558866939110856436040475483343628631669752647237383022374764500840598928369443224050549610644278891062654070338556907233273997272790820100801559103905065877603094358034768464714198525547207920731655852400863343375818389989517916649308512438192855125225626712206034024773663714653893717454346234766988951592775594075831234183413376182883367569359422994754718878466713782206450938865575626035104483012985590994240125986498824725021267726109933717676264897374862798901450504529671968799524616776342673261828018981382044890572847779941631176069900346323774006740713506497404073973526915736207962178944746805633656988098785834934862806439746990629099346090170034500467823793918922237647997123138149762819855943374996696001698712979974443612426952598054961587895961072823754761656563543311466908025593355829358734046144536500272169613247956007728391351412898966281958180684284610161759342196847499273198403404420726546590429882507383168006148472511078273030209834290456502822468072181254608055748153602763076810478972160280347843201349496283525134824762350383852909542502944567712604518384534769897682012472792105970097202807364512395460340452823508677168650426154292178421662539968122716160) (instOfNatNat (nat_lit 1733802401766565325345277620394679852347766239815315622572964679782668032714054585861255044021864873742037333598276592433467291310843961490644624765077505207965513264131347850191741470284119793957630075994413969256938453195633497016887271445416336817781642745004440536586527898488727456580818927681852921351711325312696812598455712572234286426681967942913252109139148053336500476471750541527486018009734727949628103741254635092619708783912616649140554633737059494881925511187582385006064697590053010082605665395807256439074638832012317504389357989067105943940651813825291174047439419908595445526169556262413980716960493182666424153703822578361470906722054194695208807099782541727536554406578589367111872634508629397459420021763079837662286813203481464706562634989376651378567066118995939488368088363208131111168547280311598351786823707335867892583411243164201665858953012171694770436330916530031687134135431025350536527233081253038514769485377024269706424303609422705957764954268665804988982195082182148896598717522818224014711482279164195519206231702053247136684680321713099088796932393551304171893384092176422938334759058996214506004841175363928604831375935813959000134027386381905331354483447807508711533260603308950336787255809513860306073799312381772865185095768920864033538376006728569860105578223495363654888859050721177333283365093959152121257251771881413512827844597642862977374613122011300386260298183727450760639439652970993198103076359831792314060816300595350558866939110856436040475483343628631669752647237383022374764500840598928369443224050549610644278891062654070338556907233273997272790820100801559103905065877603094358034768464714198525547207920731655852400863343375818389989517916649308512438192855125225626712206034024773663714653893717454346234766988951592775594075831234183413376182883367569359422994754718878466713782206450938865575626035104483012985590994240125986498824725021267726109933717676264897374862798901450504529671968799524616776342673261828018981382044890572847779941631176069900346323774006740713506497404073973526915736207962178944746805633656988098785834934862806439746990629099346090170034500467823793918922237647997123138149762819855943374996696001698712979974443612426952598054961587895961072823754761656563543311466908025593355829358734046144536500272169613247956007728391351412898966281958180684284610161759342196847499273198403404420726546590429882507383168006148472511078273030209834290456502822468072181254608055748153602763076810478972160280347843201349496283525134824762350383852909542502944567712604518384534769897682012472792105970097202807364512395460340452823508677168650426154292178421662539968122716160)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece139_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece139_q852_oai
