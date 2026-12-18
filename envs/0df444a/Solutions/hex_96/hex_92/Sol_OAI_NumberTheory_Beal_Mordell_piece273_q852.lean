-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece273_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:36.495796+00:00
-- url     : https://prove2.me/submissions/36642202-3e18-4d21-8364-df75d5794dd0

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
private theorem piece273_q852_oai : Chunk 7700723824 7700979640 :=
  certify 0x2fffab77b0e4ec6f21ff4d027af3157dab40021d8fe58060df74bdfeab64b7acc900ab31752ed8f566391d92053bcc7631aed194bb02c174952ffbd3ea1fbda58163619870ded9495e0a4903008a16576b3e584754e581116bfcb84d10768b6032c0a5d6a1888ec923992b89606746855371cf8594a63240fe5652023d1eccf4b68e03939a3f7ce9fb0b44bc700ecbc571fee89eacdd23803f976d80d82ea866d450287129a282abc39cdbe381bbb371246d8749c86c5030c0c7614bee8871aee3801422311fcdd5f83901e5cac90eb069c1a1f812613ce77d00052e01b1c09b71260cd44f42a11be481a6671872ff196ff6691c03d179a0ce60e1e162a280e99b0ec188aa4ef3c1036cc374f8ae754ceae1813458ed78f426c73d991c0d2e0557cac16c66e065974ea3758b7a1d0c3007294a34d142551ad8204b6405ad38ec409ce4303168f337c455d21958205a603e79920c21038c302b7688aaff4edc0a38205b3022886f08ae5e3040df77cde937f622a17b8e04da7d4acad98b4973040c0724d1edae67402578e03f84547ed04eef853f029bae0fbf67fc2ff08205496b184e31d492bbf03c267d06c13ecaddd818d4761720dcb60042cc90264540a48c02d450458a057a2b06acb0e790abf03d6bd5d33f82fe2b2d638063b10c4091cf3ad050c0b9c414d3867c5161e81ac22d5775e09917dff1c031059b1a3ab17660651dfb82ece65cf52f6dcf01952530d83de83a8bc6ba4aa0634df8df5da8e7ce3ed1effcc4f8f08c19ea280dc38656d927a76c941035687272874c9e2613e3816d5b0fae49e49c8bd02a68af2deeecc555f88a01d065fae5a993bdbb03d0602aaf52fab3b7a05605ed8b60b3520d704059a1de4f2942b7d9e808495d22f796ed9fb94c9030c32f27d4f729b2c01c9a07825d47b5c63e489bf02c0a067dd36ddc1ff5a21529134051dc70addc383d9de8170a9a2fcda017d799decd0302aa125d7c8ebd618207021620879ec921550409f3e054ac0099fcc2081e897b000bfba1278c1038181492d6f31d2850483d0c034c92d5203bf307ee081358fd0692b3068f87c5027e7421c751c41463b8a07b0d79f7086f6686bf030531c385684cf5b1e18096597ef969107dd6f0c0a9e21c26c90946ef118e06c2e838bbe9f60f049140c4e588ef48d3be68ce280cb8bd5ccf06d38c910c0b9844825d90324404c8e05eb4a4289daea43f1cc703398e5437ec7fb8b622381aa26388c2fe8175cfc50201113619ea727c1cca3802d3f5c154f6ae1988c50049fdb3762d805a37a05b61bad85dc75e00e2c702dab735ce659a0756be3801a7f94db200a32096c500bd193793c64d71e8523815bb456e8fcaa33b90243f6204265c5e8092e3812da44f681baa639e86c90272fdab727979961cf39204b43c0e13431a82034c700082c929194e4c645e18181358a02abdc7c74aec901db39da889031f74993920666f5a6c16f5cf363892403520ff4903660513be281b124f972b85d86deae4900b06101a8f0c605b21a3810ff68a1c9f38ce86334900d48785aca965dba1c638143e9c97acc96d7bf87d2c0df600e19f4398f4a38e480259231a16ed155e6d11c0bf51226b964bc0fdbee480e557f14ffc9898f5a332c08631af4be6c10e8d6909605ea4d22b8d122a2ee33cb00704fda18803d8c9a48a046d5a933f76eefecdb8cb00aa49f9ca36ffc998cb9205fc506f7cb88b4546bf2409f5d9a759f04f702bbd9601aea1761c1f54f908b32402cd503b8712a73e4e66480fd914e6a3aba4ae040c90054540b2d2519576e3f92061108fed1b47f477a747015cf5b074f1bdcd86b69205d000a4c8f1ca0ee3a84b02936807131baf7c772b9203a237c476b175af8c7fcb02978ffbc5cae77c841965812f6ea53922d5af6afc0800e1800257ffe77ffe580002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7700723824) (instOfNatNat (nat_lit 7700723824))) (@OfNat.ofNat Nat (nat_lit 7700979640) (instOfNatNat (nat_lit 7700979640))) (@OfNat.ofNat Nat (nat_lit 50809096433054550560881044505122858735767592412104959575047845816294277985265901350018834917371908663901333184338304850162041542326300048179376182743638765179232603389375654274194520331269139649799874453906115971247444564783928244813231549395305625339269856991733567531314261631868912634572111596451657992599808291396924415912385688571889394554953657405271842514981974234798471111322209232660502267308413013572047135141228965521059722019271497328871408348161721224478738254891804545530141406603330909185168948567968383813210372098391742275680876662196598953967758859000861174419101051567590341826064960705446378848747927581508540770273670764129860039820485248953604042824666016056099130343253764195491426962532954452219761270800245111644883352753143538206646749121873468472410209311670364374060816887563205625199120114647387491166638442885536076115621721629196764018481629170495826556635518945078531862607714660694426877922272818048084082884970564546432185142668956452683249351432354145332145922952960269531097279579566987656506165045069403060770739863074476045925673068795097744377635180677663536709314365776935400102196421810124255135183028368844544303139396124152386825185082042252530455921035080580436289168123619073056229311087636016802440359049268501857039526393042411785457110079331194544207717599645374324273117922947702312235112696545815675758836852085231998116196798774624857725301654520767874646531562716787383640189583850811471521125586803764376926249682396136541860967655736865426523783814751596677488469413242417322183833840113543090363753842784296927405481776922531132996301242046786598190884735089669839489799545321930575120335123998338239827105032099120577359812875505694081161912976469722626975251014039422939417381101979541181961039873791698715051214188817845146096741631043518306099501223969264727496979300378006613414854158257261791484023745632427577651224722892589430957908083670947699389186784833240283974590788312095707891526403605031328216460213988722430620999460050645857051399919712734519570655473940385822680825554483815130864656057125465164250195799390888592368078153196465334230538279605432165554480561089912037990017242634321937431671133338218032702338066315722259135602789830212988771899390789670890844858917970440121735025992415708514280362122008807527656547288228440145698237078096771064730592806672240423637856742264180727805429577517390441984215017643354229007684427683653546857065982119461891798224932416316055369394689439135941129459127354928166998103585054623913209900075462432532346351339651529917407631539097959424278419506706647399820570932531040650795357307565811632243804281915803942857672465481399591495655730702463137384012653776132110635380033383099528689815498486051364094159322159797455978874019567310669714442861393497687866910362014063597815663836803362127840641151099558420285764878295791526434560444237317434957141808843871167660555910483440289317374510189855464989355789753901279056275134426782696937283119832473561265296912409104044549457989580241493996510298205315308202129099038937652872337653795514033215338181320748229563731528054392761667324222496335617360013429277703648124937675038348986440399078347641676039551603257844034230340881626381091066126020347263442788731894544365346875724959147197731639833388263018388571126383437089461701454526925970933512176683583617264551802175489) (instOfNatNat (nat_lit 50809096433054550560881044505122858735767592412104959575047845816294277985265901350018834917371908663901333184338304850162041542326300048179376182743638765179232603389375654274194520331269139649799874453906115971247444564783928244813231549395305625339269856991733567531314261631868912634572111596451657992599808291396924415912385688571889394554953657405271842514981974234798471111322209232660502267308413013572047135141228965521059722019271497328871408348161721224478738254891804545530141406603330909185168948567968383813210372098391742275680876662196598953967758859000861174419101051567590341826064960705446378848747927581508540770273670764129860039820485248953604042824666016056099130343253764195491426962532954452219761270800245111644883352753143538206646749121873468472410209311670364374060816887563205625199120114647387491166638442885536076115621721629196764018481629170495826556635518945078531862607714660694426877922272818048084082884970564546432185142668956452683249351432354145332145922952960269531097279579566987656506165045069403060770739863074476045925673068795097744377635180677663536709314365776935400102196421810124255135183028368844544303139396124152386825185082042252530455921035080580436289168123619073056229311087636016802440359049268501857039526393042411785457110079331194544207717599645374324273117922947702312235112696545815675758836852085231998116196798774624857725301654520767874646531562716787383640189583850811471521125586803764376926249682396136541860967655736865426523783814751596677488469413242417322183833840113543090363753842784296927405481776922531132996301242046786598190884735089669839489799545321930575120335123998338239827105032099120577359812875505694081161912976469722626975251014039422939417381101979541181961039873791698715051214188817845146096741631043518306099501223969264727496979300378006613414854158257261791484023745632427577651224722892589430957908083670947699389186784833240283974590788312095707891526403605031328216460213988722430620999460050645857051399919712734519570655473940385822680825554483815130864656057125465164250195799390888592368078153196465334230538279605432165554480561089912037990017242634321937431671133338218032702338066315722259135602789830212988771899390789670890844858917970440121735025992415708514280362122008807527656547288228440145698237078096771064730592806672240423637856742264180727805429577517390441984215017643354229007684427683653546857065982119461891798224932416316055369394689439135941129459127354928166998103585054623913209900075462432532346351339651529917407631539097959424278419506706647399820570932531040650795357307565811632243804281915803942857672465481399591495655730702463137384012653776132110635380033383099528689815498486051364094159322159797455978874019567310669714442861393497687866910362014063597815663836803362127840641151099558420285764878295791526434560444237317434957141808843871167660555910483440289317374510189855464989355789753901279056275134426782696937283119832473561265296912409104044549457989580241493996510298205315308202129099038937652872337653795514033215338181320748229563731528054392761667324222496335617360013429277703648124937675038348986440399078347641676039551603257844034230340881626381091066126020347263442788731894544365346875724959147197731639833388263018388571126383437089461701454526925970933512176683583617264551802175489)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece273_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece273_q852_oai
