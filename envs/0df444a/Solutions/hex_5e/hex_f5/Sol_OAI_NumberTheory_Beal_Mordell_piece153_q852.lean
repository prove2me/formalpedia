-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece153_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:47.833012+00:00
-- url     : https://prove2.me/submissions/869b287b-f0b6-4832-a58c-1fa705337a91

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
private theorem piece153_q852_oai : Chunk 3814090281 3814352712 :=
  certify 0xf6074715f802cc2b1c3017975b88e5a19536ca78f7fb20649e202e6811858bafae86e9be2e33ba21df80cfd32dcd9ffc7f971ae7a8d6c04ebd033e4e57596df6578262644109c8919f240fc816d2d8514bc777e02cc08465d12f21765f6473d701b0288c6d35bffdb78cbaa1a08a66c6eb10ff4d036b19a6e1bc5569911d5f66df52f0cb7c502783a84de80a95fdd80d253e66b79e18e70391615502beeabf7a4098569cb46f635df10fe73712fcb023065bc05f95598c49f3c07c7ac6fb682c701a60405495360c5631fee76b8009693130c0a08838f986abbd1f51617dc35b1ba20536d803492eb6b2df0e3e5867eed831837082781d506f4d3ff66e2e6fc09ddb519f4cd62c98e080b7a2ed217e743ccab78fbd500696e8508d551d2a45e0954bfd7944dd704f0316b97fd6f2f5766bea5ef986f2d04d694502e4e6f79e5e515365f17857bc2cd31bf03483373a9ae4a93b7a02db6174af8745262be24b440b10e45c6d789d86ab55331e5ead1746670c0c528b94d25d4596bd7984368c2db32daa854c0c4c8554fca3ca37f27e48169122c64b27df38b9f1c0ce151e42e9a204e37e0555c21218d7324cd7a33306dbc4c9b19370bd6e7fdc196458c34137b9c5d53678bd84f4c0bd0dc98f96f88b6de56c62054f4d9c17e08e1ab56a66105cc3726b388f24aca7dd4c74b0fa49130c0bcfd50f4ac75c65a5d88fb6fa394de70be04be2cf07571bdec3aca72ccca47acc2496b73af5ec9032e237f11c5259759853cd2d6bbac19b07277447d7c1f16c97c5d1337223f34c67178c4847037ec186f4515551efcfe08c6639e5c19de46ea5636fae2eb3cdea78c46e8151bf02f9db400b4115451f038b5bdccc40c302a28f81c5adee662061816676de2aeb37bfed94c0ef5edc0003385d51a403817ed2cfa342b6f9864ace097a5103536fddb6ebc8596f586ef4be0347f603b0a53e5373cc10d8954183899332d3acf86524a2175f7cb0068624d3273517ec718091052310283d2b34062ae767172841dcad228170c0c28df377261e6c64bd58a13bd4201cda5d7fd46cf5b0ea78823f8d2e0afcef2dd7037e17337c754bcdb7559f8e13f88b006b0bba9d1a1c46e41ff7fea52a6f550c6722dc1933c3920a17b3c0e9b70df8e6ee5d9dac2d5215be9d48102f240fbee685d66843b817e059cf1e324387a536e751c795bc66c1716cbcc32114a99dc16b04f9a046f4f54fa3689991db03908d1f7cdf2a197d54961c4505ac8f81d75ed1b9b90561ae3ed531f58cb4b32e71c644516978a44b7d302deadb596a175d96b7020f988b92fe8aecc5ddf12af83962c341b548aa46599e7a38d65b84500fe541db82d35d53658f3e6f4c1e8a1c84d01d5d8992fc9b5abfa21814e151cbddb7d2764df4bcb96f5f99b8e8d5eeddab42c5431d72a2fb8f302b74768b5301f31fda9f9e8173dd7f5835ceeff7ae943670526d58745fd74225360f98f5e854c69138af644d1bfff942f4c09b9d896722e8665c56237fe0f1bb0b1f8e5337f21f3ab5642d39b835232a1e5da571f2869c6fcb009b98e1d659361495b8e6a9add03cfc83cd03d056a6155312c59d81508c0ad770b5e97f3dcc495e31368e274542d549b77b75290c73c269bce1ec76b634409594a558b9d665a700446bac375ef4e89a35cd02412cd7b9a91fea400e3811a4e931f54e35f94fc0a99b22e51c7b9f050c7bcfaf42811b72f59eff9bed3fea94a032822b3f727ee5d17baa01ebce79186bbacd399d6fc0ed641c6c74c064c80d086ff5376732cf399d570b66817ee9f88a4a19a06e80f328162aac69cb5495e2b931addf816a097ad79abe53c38ff72d5f9c07138ce2a2300d287ac56ba7e7f662dd9cd83955d34c0fc3510a69ee1f65d961c8efbd94c009ef6c7023d0f6072d7686075f813a8a2d2f18c88daaf52982d9c4dab40934a54229d94ccb8ff143a1b369c9be5c5375c07ac357bd759bc5a773dfe1df394876949c3f2f56f222110166dca5a21cecd1d147490348b1f931c0a3e1ef501ee559d1e0581eca217360cff2407f8a4983c4b0f356e08149dfee8ccad812fe31bfb4e2e0a7ca3ca08be05ce09ed6c98b820fd3c4558f7fa1d4c0f117889efbcef5a7536eac71bd60bc81da4c4df2eaf398b1e71c59d048a529a747778fea31dd0cd02e2cf85f48b3598edaea5899bc43f18bf026f9caa545321e12d4ae66ebd9c0cb15247077b498b583ad762f2a279ea8d3c875c2780419406d84d62334ee00139ffffe825a77afd7c25d0db119a06643a338d96ab6e63f1404a0afe326e603d74dc296039fa147cc9ab282a1b353403de8fc9857d6dbbfb98e06245e3f84240751626f2409a47e12b9f5aa1e3a26960613d8d247dee9a95294701f8a11d15d43a3aa038a0611aa431505b514761c7028676dd1fb33b0d3ef6920427ae3ed1fe29a3e1fd24094be71901c1d2afef48e032bbc3a57c240f08a347029487d17ceb3be50a28a0404caf089e21797371470258993b68e40d043ab63810c5e3c40356d2396a31c02d4acbf9bf9cda467e02daeb41785a21e2cf4080186800d27fff97fff6800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3814090281) (instOfNatNat (nat_lit 3814090281))) (@OfNat.ofNat Nat (nat_lit 3814352712) (instOfNatNat (nat_lit 3814352712))) (@OfNat.ofNat Nat (nat_lit 24524564845743288384910586427203076747749704587196026432961858623618191371832697403869918900034843760809695162142388718827068854942579247909401921678997559441338848201984732434765945646934622542114197031405862171877949468667284585431295281592473865986564455812845902726434906849042216796391076221556621905885865024049510665111276341652020385226027135353489573461154297157855266561972936085864757821101051944926536316681428386120296223120778627354586431364042798265446587595218345678914918488281108619875603329377266008953606290968582704753859246553376869154665877387602202742751004393575347801574141560970207305056402449457827182221433722031313092997523304587124983140678520197056486036670948122288059171892182595519352652526033373189937985058769992269892214211326249413147469521254211335274202915223312430167227376213921377559231698184191136726216423990243430876910726188253572553454025767938182210177915417099490365875643507109071027296289323216074090581523137137449203194936231128127345792772796509941514370526405084253581618213848527734303695766653388552874358743443560351799036209501488369841751351009895966279220733587423608616346912275759341548133505460411746324580207249703933830261652606533663642238764033502457518274991629070277397595904539610344370033866414883258391925903934795508098874044979238040996700137768387270120160241568072711550930088918991018383455436913684084583024419750115204566666024058440169788813897985231569854250172344890261716054999454004506472712301549259403273163049306589160014499163039387060267809864847080927201648085897750110290647245192462503837609184189934397846081038872684799535457625807782467203631059166789146670963377069684761176431644969729290437731342905974151302731874766324882350516797100781719162338640758261159192758016582151680691130048603775755700385006521299280929219583316987120299759430102447571490593436013571898177222376219771765512657480874130039213735752074024571733423385982252784073008450016081788510522019718364075177106503669782759380118019863717010184052604592516198761164851938334691534018335451422326172704849862576813988526703451918272062951672010395815939480326176607680060662434566575482401088588994145352034803584597740658096917781729972095545584069503356085734776242428935882470964381537374261085055987538577249013310035731388155964969195035731879785460871981761323327901650289058518052395610187920239872060206185885269005147964816827271621417474222798980658250201848692200432313390685231052026754431931964639609440774026616788141931696553004095737683133390099409512546468850165047115273908995197482570709995190757274839346173364362431664926652822079708098129019334576160042796881593648531012022855647573400772561659593390124441638180910899778161089805762584128811615263175056531782873683381212904281995086995362858322826415394100260790423793346831555143588371921042868618004063288737200994323017930491244517876416168598238612118650954888287108351543666414619723176991032846085016019513798139703197746287204839721284720385136038648119001677882944078970981812694611157451493396875178209906985418793620045009404678874525898747814909058924684793881792073310617691717600475646542608783249018055802495985193804356788734667618262369779030908372072456853154193266024592014498661749296127287417924988005311640855320262987666008815520446222108174621105197600511200406044749400484424846694438780815670261133668906846009874266584629218675149170666181821321228853766299151514255760706626762221960930159411989441630680984941433070251925767613040959429919248036343623796425264748070062629695223635942769268993275542636968450589158881282676909797501183608131217313440823651094746274526827051511909705886220019427608073787845089495915615455331725521564536393283313773547876357956465440337813299609419354809955574436480236767097889010152072105389250778858755607144506499868858024248606306672095881853456065918306066618877325238633116699077329745632746747295014399842180448218200359543549970686650025756125274300950165952283387612663952211874699518906483750695876666593500743870023619424589836018314880348260280113197729348927117157420201775267199102621136248550481462895344378481959285755152117671346935264393381573263307076044294698023581589106532227151198399156332495607807380080145485255533128454686250287503241080949066542356299876447877401618930185796904509583027316569341230693637059676136028221920983678509678923171154531898269595613225731932481187981254728583576401231057519517368320) (instOfNatNat (nat_lit 24524564845743288384910586427203076747749704587196026432961858623618191371832697403869918900034843760809695162142388718827068854942579247909401921678997559441338848201984732434765945646934622542114197031405862171877949468667284585431295281592473865986564455812845902726434906849042216796391076221556621905885865024049510665111276341652020385226027135353489573461154297157855266561972936085864757821101051944926536316681428386120296223120778627354586431364042798265446587595218345678914918488281108619875603329377266008953606290968582704753859246553376869154665877387602202742751004393575347801574141560970207305056402449457827182221433722031313092997523304587124983140678520197056486036670948122288059171892182595519352652526033373189937985058769992269892214211326249413147469521254211335274202915223312430167227376213921377559231698184191136726216423990243430876910726188253572553454025767938182210177915417099490365875643507109071027296289323216074090581523137137449203194936231128127345792772796509941514370526405084253581618213848527734303695766653388552874358743443560351799036209501488369841751351009895966279220733587423608616346912275759341548133505460411746324580207249703933830261652606533663642238764033502457518274991629070277397595904539610344370033866414883258391925903934795508098874044979238040996700137768387270120160241568072711550930088918991018383455436913684084583024419750115204566666024058440169788813897985231569854250172344890261716054999454004506472712301549259403273163049306589160014499163039387060267809864847080927201648085897750110290647245192462503837609184189934397846081038872684799535457625807782467203631059166789146670963377069684761176431644969729290437731342905974151302731874766324882350516797100781719162338640758261159192758016582151680691130048603775755700385006521299280929219583316987120299759430102447571490593436013571898177222376219771765512657480874130039213735752074024571733423385982252784073008450016081788510522019718364075177106503669782759380118019863717010184052604592516198761164851938334691534018335451422326172704849862576813988526703451918272062951672010395815939480326176607680060662434566575482401088588994145352034803584597740658096917781729972095545584069503356085734776242428935882470964381537374261085055987538577249013310035731388155964969195035731879785460871981761323327901650289058518052395610187920239872060206185885269005147964816827271621417474222798980658250201848692200432313390685231052026754431931964639609440774026616788141931696553004095737683133390099409512546468850165047115273908995197482570709995190757274839346173364362431664926652822079708098129019334576160042796881593648531012022855647573400772561659593390124441638180910899778161089805762584128811615263175056531782873683381212904281995086995362858322826415394100260790423793346831555143588371921042868618004063288737200994323017930491244517876416168598238612118650954888287108351543666414619723176991032846085016019513798139703197746287204839721284720385136038648119001677882944078970981812694611157451493396875178209906985418793620045009404678874525898747814909058924684793881792073310617691717600475646542608783249018055802495985193804356788734667618262369779030908372072456853154193266024592014498661749296127287417924988005311640855320262987666008815520446222108174621105197600511200406044749400484424846694438780815670261133668906846009874266584629218675149170666181821321228853766299151514255760706626762221960930159411989441630680984941433070251925767613040959429919248036343623796425264748070062629695223635942769268993275542636968450589158881282676909797501183608131217313440823651094746274526827051511909705886220019427608073787845089495915615455331725521564536393283313773547876357956465440337813299609419354809955574436480236767097889010152072105389250778858755607144506499868858024248606306672095881853456065918306066618877325238633116699077329745632746747295014399842180448218200359543549970686650025756125274300950165952283387612663952211874699518906483750695876666593500743870023619424589836018314880348260280113197729348927117157420201775267199102621136248550481462895344378481959285755152117671346935264393381573263307076044294698023581589106532227151198399156332495607807380080145485255533128454686250287503241080949066542356299876447877401618930185796904509583027316569341230693637059676136028221920983678509678923171154531898269595613225731932481187981254728583576401231057519517368320)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece153_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece153_q852_oai
