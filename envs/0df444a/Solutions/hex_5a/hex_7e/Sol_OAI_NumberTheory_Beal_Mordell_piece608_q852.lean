-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece608_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:14.886898+00:00
-- url     : https://prove2.me/submissions/cdff929f-3a1d-481b-8eee-053f0df2d492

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
private theorem piece608_q852_oai : Chunk 30804571996 30823652272 :=
  certify 0xc000740003c001b40002e3cf33bfa8d330e8b87240c41fdf9400becc9a0f8e01a1f7e31939a3b8ea584b01d348b4824b2b24738fe58066e518430576f5f7e71c0d3bb4638563dfe45e08122076bfb88df5f7473c903b80f50ae03d518b74e38046f2cb2be3f9c638cc50260805a62ecd8210be180fa7f892e2948ea983c500724ffd81a6ca04b7a008efabf4cb7f9329d0402ebb4f443ab005706080662ff90b439ea52cf45cd0354f1110584157f9ecee5818d5a0d780f8cb54fc100f43d8c58aa90d1065889a0554ea38dfc1a0ebcf40190f6380457552b03964818d13f1214cda4debd006e9a90d369d368d0fa9201e2a31284c29b2f681324006d8499483ab967b798e0551f43479980f152e514023b8d6ad9539ecd32d639aae05c3595866403e4ee3f97eee70e2e4c4947786012e2512219cbb8abcea13402fe08c60e8756e9db8600c938aec692d508b9f221dd700c3c0f7a8fd388a71e637275c0a1c35317d0b240c6bfc3c0936f29dc800f5487a974614629601db4c0ad17691af353f5a741955adac14a79fb370c028120a9147cd06e5e80c76041c49646b631e4d4d0000da4c802ead4cfb58a0193d6c94313ee6b1372fda0db03387a799514baeb9d7e395daab54b49e3b28c6674c00b02a207df08586da061ae286583544ac100cdf607f1c61b7a3affe53eb805326c7818d65f3b8f70a3d3a7abfb9b01d807c6008436675abeffdd72159001185b01f919e369d4001a40001c001940000b74534043de8db0f318cb017e09cab4b2031e96569203f076824c59993c021c700d0d57e8600336aad4e3807d136d756737e93d30c04577fc80c081c50aa081537a8e0a2807a6fb0c5020dc2b6489e5b46326181a0cbb94425de94aec06cb715b97e6de145c5a480c0c07899d31e323cd6d8f8603651fb4685a9f6b70153001ac8f4c71da06180cccfb7c6dd84061710c050c53eec66c34a2d1489606bf387a90051c75d7040344104c0cce2c9e580467a60030fdbe694e7f6d3b34ba931588b47e7d038e02aa59d63c931a8ae40c3b67f4e2b95651a7860051d6684c6419ad409ec31d6924ef97b518606c0efddd01fc8dee400f5438b47adbed2d7b91cdae01cf80884fcd94f0e3c37706d2ce7ae43f72b8e0124c40255c91aece000c5ffffe000bdffff69b074d0a8b45b7375165805ca7795b1d60fa10cf92c058ef9c584459d0c1fd6481ccdbb0ab0d08509bf71c098268da059196d62168e000642cfb17eb953f7c3011a4333c77c00d4fd8206509be7a71e15d94d91402ad2346fd93caeed7e0467b413a47bdf1af78c7023481cb89b7a1f25d80ec50648c71454393471c027c4dbd565f34557600964293418266b45f0a7340e73c1368f339419d7e01d7a0fce5912231c86b64d30319155a0aff7775b790005affff900056ffff5e05ed68a24ae74dafc50007f4535053ed43e21e2581b65009f529e16f45c4d2c08002a80024800077fffd80006800048000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30804571996) (instOfNatNat (nat_lit 30804571996))) (@OfNat.ofNat Nat (nat_lit 30823652272) (instOfNatNat (nat_lit 30823652272))) (@OfNat.ofNat Nat (nat_lit 132028603402127362835930448456298286763308576808546707024854195935110219751729489930271104401940700840963826401958325769874079187986560728194236658095975427948403816672934583423809613199980731974531443249992187208143070439390825631716837389825806968307730790983640119199596282129521297328410234316934829789617230511598683760419940415533491183126776530700789024699642874717076250811270667312304823095694543388468017792439955200854167334047099974131878070283145605862616958244096157443103213561279161217491004264103760221446015022560612874321543538363978018263218155152106625826349070679925255478342749436385535914769703335902448028158484883315941883060355478866102506456692432327146222747112369368912662970856270935693683382729222797372818603853231648372388563554499817202763220835055175224185226113888490236743755082619137896562859569436708465254295097413538973547475536493224780726864805970013303602961053603297860883396448340960526995672211726012186621463568821914209445248284024358137459753827845871445750652022547884688034891339359394758580254995645183254598199029174255012862493250401505467894880515048090893691749336781908806853687575672545133436808175565792949466715704876534922113224135213387477802079816349899863447105832881436779441282139181325856635438056516235436114947665766168547999822601851589997439014515629601454385675847388776760521799226265837373729867253464961328655539695224658506652031830685094377679454003580213587400549111715605293201654346244179208145781562575459687026365609945702576434743429476238062147225422888858178401876662872502234673779129010878708538590121161977952520167324836662114502971686754064997344191324688562796852858436925945130139222816011567234548860450580439492950546045500371429835389281481021459714941416426593671430460308192869997715189031213591032672044911819759164343566335868639462490102915058248450513015534151061021909831972448544516191719839427532590020882492599646165299812681065590624615100980062566943155187378247160782530658066187328444233735852683947882771034644487558971715632243719790260604339265563540256080548550913670731219726976040804920063010665577123618499650441757740857422480112519442963464209644020724527734711173572927010506889927147531938835659360828746488226267235657235737420643160468058011438208525515984538402089668590633450038991692043588026350451905612359586949588089883862732835339334079589043136919532472815402951110536730416512169487876914980664215250035920593046920508899689409787334090144755873042072100154851037949746421750354020864308653705972709726112212613483030787072672225990483549011018226597895) (instOfNatNat (nat_lit 132028603402127362835930448456298286763308576808546707024854195935110219751729489930271104401940700840963826401958325769874079187986560728194236658095975427948403816672934583423809613199980731974531443249992187208143070439390825631716837389825806968307730790983640119199596282129521297328410234316934829789617230511598683760419940415533491183126776530700789024699642874717076250811270667312304823095694543388468017792439955200854167334047099974131878070283145605862616958244096157443103213561279161217491004264103760221446015022560612874321543538363978018263218155152106625826349070679925255478342749436385535914769703335902448028158484883315941883060355478866102506456692432327146222747112369368912662970856270935693683382729222797372818603853231648372388563554499817202763220835055175224185226113888490236743755082619137896562859569436708465254295097413538973547475536493224780726864805970013303602961053603297860883396448340960526995672211726012186621463568821914209445248284024358137459753827845871445750652022547884688034891339359394758580254995645183254598199029174255012862493250401505467894880515048090893691749336781908806853687575672545133436808175565792949466715704876534922113224135213387477802079816349899863447105832881436779441282139181325856635438056516235436114947665766168547999822601851589997439014515629601454385675847388776760521799226265837373729867253464961328655539695224658506652031830685094377679454003580213587400549111715605293201654346244179208145781562575459687026365609945702576434743429476238062147225422888858178401876662872502234673779129010878708538590121161977952520167324836662114502971686754064997344191324688562796852858436925945130139222816011567234548860450580439492950546045500371429835389281481021459714941416426593671430460308192869997715189031213591032672044911819759164343566335868639462490102915058248450513015534151061021909831972448544516191719839427532590020882492599646165299812681065590624615100980062566943155187378247160782530658066187328444233735852683947882771034644487558971715632243719790260604339265563540256080548550913670731219726976040804920063010665577123618499650441757740857422480112519442963464209644020724527734711173572927010506889927147531938835659360828746488226267235657235737420643160468058011438208525515984538402089668590633450038991692043588026350451905612359586949588089883862732835339334079589043136919532472815402951110536730416512169487876914980664215250035920593046920508899689409787334090144755873042072100154851037949746421750354020864308653705972709726112212613483030787072672225990483549011018226597895)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece608_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece608_q852_oai
