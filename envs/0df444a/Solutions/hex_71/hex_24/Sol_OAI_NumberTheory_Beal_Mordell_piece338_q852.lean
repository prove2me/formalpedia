-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece338_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:56.483468+00:00
-- url     : https://prove2.me/submissions/99abb826-e0c6-4eb3-97eb-7a5555cc8192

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
private theorem piece338_q852_oai : Chunk 11463800520 11465566248 :=
  certify 0x2259952cf4613f6a4fc03cf4218fb61b7bfd041859ae04fb4ec96444c992e3d275de89225754d8d7e02464b49ee73ea7b700ca0c6ffe6acdac0cdc2c69802a35828ed7194cbbd54b4b1b8ad336cbf6e481066f9c3a588a48abd0106c2d96e7973f0dc78e597b201e362ce6fbd5ec3c0f63948e247c5670ba280a139ef7a1485fd3903d820dc7992f53d9dce381987ca24b2fcfd64cfc015816fede5f9393c36aa9e05963c0f3dadbcc3b267f55edd17561b67e044030a897d8ab31fccb2d4e07b932a838602e3bbace75f99a6e4040beea01a45c845ef96481bdb8ff28c228b4c2112c02a40a09eec765a201fde99d2c43d10ee9152408adae7a5d460a509e0802ae3b190215b40afef470b5c059d0a0f56e9407dc7a7f3e76ef9d83b919408851027f38c3e0cc2a61a8c4f674f2e9c30e0e8c7039be5e61f39d55e2accea417687334a9c503bfb33e31440015bffff46c641ff0e557f561c32401dcd5a501d791cee04f9604c225fa8d6fa51ea7b724038f48c8320f7972ab2281cf8fcd6d8bdb9efcc1016aa614c0f4a752354a9200b16f65afdc7b9b066324054fcb8882c486b881de48136d0cb1c7df58d0837490106885bb7daf3d3e18203bf6bd87e3ed3c9af40d1ca52828a668e7ae081c39fe744dc7f4d6bb0c0a60cf263bf2bd4b92e281f10da72e0827b8953c5011e84f9c9a2bf5944218184de986febcd5d27b0c055a2845866d03390d8601c75feabc91f5c573040af05760dffabd11020818cb4487f0416b06afc0d5f1fe381d2d21ca738e07883472a4ebec7b702ca1fb40ea7e04715f8148f19733cf66df1efc03cefee54c246ef8258607032260caed4be6bb01c32c97a018d899fc786580f681d47e18eb0cd3d01a267c4c93317866b469206160e1a7c824caf3f5c7012002018e911eeab7a03830198b0a7db6d761f71f1a4729ddd4ce96b700528f65bc210ad45d8080350a3709b8a3f04261d102f32be2f2b4e7769e1c3d4cb84f3b1273810f3401a964ffaa2272bfd7e01f76de88367b97abfa234d540286f926cd2c191a7dc2a7e62ffdb4bf74431c08f7c6c1fcbe4cfe17e01ba5af22e5df311d8a05813640297b1b53e7d7365f3b7599642ee6e2fd623240c6094b5b2114a6c17e042510e9995ea362fb1c700d631e17b0ad53a1d81c45a6e633d1b21f967d2c01496ee7a430c6dd078602260dc302f3179a3dc34b0352be0354054576665af90ddf76230b1d2c9032120bb0c76b39db7a02419ff6a7719b7a4dcccb02e923ed67b0f5997f283274aecfaf0380a4b00bc087b9f80314a6288a01ef6b67020aff65bb00669f4c0017f224239c72780df71afd673bb6cb64b8fee2d9e058fc63389604e419b2150933e4879efb5b99577dbb8e0338b5eb2f25f0185bf00a6f9194b60f3e56a460636b813a45fc3d0ab526b8f4e83f3f8bb750a014d215a206099fc5d4cd7ec3635e258e0d92ee6ede081994009283deaac6e357d0c4bf839ccd67960611cfb71d86743079dc7036463ed98fcdd257200fa3930f56ae26c29969c354023907f437640b5a7485425ffa291f54c4a0bb3c02e75efa0f02d662854c60c4e3e7ab3dc450317851de44d353051b434f186053394dc90324b31152c00d4983820673a8bce8a8d71b6204fb83610f67745867a8e2f689035e3de47f5df23a33d6564e9db45b6c015338d36ee4f5df756e7ee7cefafbc898066cfda7133fe45c2845620a6aca95dc1c7aaaa91d5d5786a830b3d90054ce34dbb93d77da1266e53ebdd86012b184c871ac248eddc584721d3a64995c13fc8a0cc700cc3bb73672555980103b30296ddef49718045aaf9337f8ab67c5d9bd97b815c49c1009f05dcfdd151b1f3afcd5968d1c405e1d01471c570bc8e131df76cc6342acaa79930f66ee59d103a43c977bc437591ae3d6479f7eb64261a377943bd76835cac6669d8007f7fffd204d0388761fd3e46ae960511388a63712e332b844b00ff4288f018939544522580dc2baef639a8132bca4900b6a3dbe204da11dee181859bd30061649e22fc0ceb6c6ff68ccbed0e228012cf1b5412e0fdc4b0c08007e80048800007fffc80002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11463800520) (instOfNatNat (nat_lit 11463800520))) (@OfNat.ofNat Nat (nat_lit 11465566248) (instOfNatNat (nat_lit 11465566248))) (@OfNat.ofNat Nat (nat_lit 75036737346808921050379314504306796225773273148645998198281814841056129325144443432988623326387047794192291937735730556589843868024344033835764836815351857123795767359610951914382213631779483408459151588818088917830124743698581149766645978041702954418231611567275290997586192105406524101987519694932387103891445239064094646273759708661295960349221146735339432528389204998831964025729940884493851877354760933647755637484369818756300236120641764910964749430034486391236375770609747977027060044894808544557264604827969513317568330200506262725147804887935536037876846525361676322493102019474892854262053001244795403020654905067437708486796795832808295216975715346227037166509518451849142633675217921337338442019199576499827412156958990155871368279416621277041292054274828543755586584428263294994650786363624050843643205834503951162900476795568993551250694384891600776633772205861629700305677349078645106810803470332779337734142952226570305737329274345775901198240829356838115541390392897906496585995195178863483391045435855225931733072023642895566768225202972698361725810787892217778023888360068811825350089749187441278052773293084951758817897368662972386627238099454017481243342581440360602099960285840084692316388114274498943073777443881915644838281469893418066671286487511550857135061858344470313262518886418109642684769084814079681258550045111977845984780794049971147331320124373526457135809070463752072592020724357114050504223271832733855639701931796390332312231045419732237543083550005449925855278611593355244046621310398541115476987330827057030652751444244929746242414613632572331714006708968511895527882213789768761527907041413635537281173568307107835846831081004421914448976351860878063404892270902984788024120556226174310299478323487855672567945480572376755646220633530003397416095263236168050262596137012988942965740934859933720826466079390869662135129186066149785115916555139824211636863164869901693835607698451722236034642418690701794259552915066833666257726087331375521433961472259934671460883112707487899236671009773110382202869086440253999763740099766592132957615606979139963369911295397311090455034433093453215413837591635722737914336711071440549421357668498726887570110311488517637602072586657113563531728000166135757460885130942118224297767483332656308995900759450878178621380092263363339124095069569589808510993735397931059049134995620339425502923676009686288351281888355282021951792033704974216066032724092601027133171027796018954667341390792918436196704293587247647455945941729961525004525247281787195704398127772750886858066248162626452211803681642753454817519430119265834921300442072609736137714424253638938650599895415018094409667040576480127207916303547466818352930550958754628516341870176319271703914141160608533794526598203580328941820145423320598045758882712001704385872927190723108892588703973094681780704642317340339570057044519557719586489511532847836790446783589833548204736590890921659936929902495992119179862385073062748094994016068790689406054085146921913476863868056939659906777460666263055654783953462275582270115275229988629124579102228949080956461394579907630788799463953255307103302709119183695300088909243127027141551868848998887271692802882697020352522392671889266244448059506303051300033308080065668072736465460273085317206491228703347661791735377546595330835320948217298373023024934445746470234414084865306199587949445142262712535293173693554252995891455398944169202583117539810859596891000375054060560838863633181060768220420185779853218764012333952453832474685457524688215424421199576645212197840817882910258246864527232038668212375740780216459291711782496693125122) (instOfNatNat (nat_lit 75036737346808921050379314504306796225773273148645998198281814841056129325144443432988623326387047794192291937735730556589843868024344033835764836815351857123795767359610951914382213631779483408459151588818088917830124743698581149766645978041702954418231611567275290997586192105406524101987519694932387103891445239064094646273759708661295960349221146735339432528389204998831964025729940884493851877354760933647755637484369818756300236120641764910964749430034486391236375770609747977027060044894808544557264604827969513317568330200506262725147804887935536037876846525361676322493102019474892854262053001244795403020654905067437708486796795832808295216975715346227037166509518451849142633675217921337338442019199576499827412156958990155871368279416621277041292054274828543755586584428263294994650786363624050843643205834503951162900476795568993551250694384891600776633772205861629700305677349078645106810803470332779337734142952226570305737329274345775901198240829356838115541390392897906496585995195178863483391045435855225931733072023642895566768225202972698361725810787892217778023888360068811825350089749187441278052773293084951758817897368662972386627238099454017481243342581440360602099960285840084692316388114274498943073777443881915644838281469893418066671286487511550857135061858344470313262518886418109642684769084814079681258550045111977845984780794049971147331320124373526457135809070463752072592020724357114050504223271832733855639701931796390332312231045419732237543083550005449925855278611593355244046621310398541115476987330827057030652751444244929746242414613632572331714006708968511895527882213789768761527907041413635537281173568307107835846831081004421914448976351860878063404892270902984788024120556226174310299478323487855672567945480572376755646220633530003397416095263236168050262596137012988942965740934859933720826466079390869662135129186066149785115916555139824211636863164869901693835607698451722236034642418690701794259552915066833666257726087331375521433961472259934671460883112707487899236671009773110382202869086440253999763740099766592132957615606979139963369911295397311090455034433093453215413837591635722737914336711071440549421357668498726887570110311488517637602072586657113563531728000166135757460885130942118224297767483332656308995900759450878178621380092263363339124095069569589808510993735397931059049134995620339425502923676009686288351281888355282021951792033704974216066032724092601027133171027796018954667341390792918436196704293587247647455945941729961525004525247281787195704398127772750886858066248162626452211803681642753454817519430119265834921300442072609736137714424253638938650599895415018094409667040576480127207916303547466818352930550958754628516341870176319271703914141160608533794526598203580328941820145423320598045758882712001704385872927190723108892588703973094681780704642317340339570057044519557719586489511532847836790446783589833548204736590890921659936929902495992119179862385073062748094994016068790689406054085146921913476863868056939659906777460666263055654783953462275582270115275229988629124579102228949080956461394579907630788799463953255307103302709119183695300088909243127027141551868848998887271692802882697020352522392671889266244448059506303051300033308080065668072736465460273085317206491228703347661791735377546595330835320948217298373023024934445746470234414084865306199587949445142262712535293173693554252995891455398944169202583117539810859596891000375054060560838863633181060768220420185779853218764012333952453832474685457524688215424421199576645212197840817882910258246864527232038668212375740780216459291711782496693125122)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece338_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece338_q852_oai
