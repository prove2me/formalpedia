-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece289_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:17.933484+00:00
-- url     : https://prove2.me/submissions/49b324cc-14d6-4698-a79f-1614e0950502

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
private theorem piece289_q852_oai : Chunk 7714071972 7715248840 :=
  certify 0x380c0c06060303018180c0c06060303018180c0c060603030181a8861db18c057f60be12a18dd809808e681c2069681a0727ad703017bff8340a0c491514bcdbed180a47382cb3eb22a2979b7d5303016bc2e305c36ed67c8d418095f9bb65ddacf91af40c05659531aeed7d1e8d9e1a934012999ed6d3235e6a78606e37119465ed34daf40e0a19fac5f40230bd2a3e83644e4996c815f4eb3a469acb03d2c1427d4571fba362980d14a466e1560934e384595fdf0c0708435b4985643b187647ec835a06e71edc10e52bf5bb6b719a9e00c774086c5d6ec34dc3720c15e9a5a38284c97fd16e8b8ee6b79890ce535357337c6f3379200e7c6f2ffe92afe1874cca9d8b770384c97fd16e8b8ee6b798906f839bccebeca2ff8a00f46d23fe826c9d30dc521b0ffd3594f2820792d000d1c728859959d26c4efc7af12c28b1293a207e2fd2d28cdaae16d9c0456e4ab927866732cb5aeca1538d4b3659fe89f2e3523a3e011d3c0f03e4585a30daca11a2802a644edf79ab0449c1038cad824799c587cc5f9ada872054376cf158da36c9a1a8e812e89f7156646b839b5aa0106d5e0801a0ceb6e7ab8a1bf0cd95e14324b2693f82227ff621bf0f73e223acd09a5ed7fdda2ce71159a07a8ea9fd3b52aed7afeb398cbb5247a78d1221960c8337e02e6346d7522478d201c42b8e066fe70464b6a2aebface632ed491e9e3c3cdb6123ab77088222b548ce47a21972392281926b9d46a8a6f932ed5d91a9f3b0334a9c5174c2381197511dce72ea90cef90a5b896080f49086981fc32c1d8695fec96b84ca4789ff327e47e4d011b80cb6c7f96d0c390000affff90017affff4db06993b7565ab2ecc72c075c32b2f5d366d0db2de680f1506118fbb0d07dc73cd02cf57c97baaa1ee8d5e6580d40520ae6a503125b30cd00aa583cc99e3a3597ae380d5a435ecaae1946aac5027eb63b2858596b12159206379d6e66beb8399331406904bb9bf7e50d1ef7e481f3aa2c4bd21016a48f1c0ba0e9ae08a6a0708ead9603455ee689b92470931f240c3ce3060f3ae2d5a05e480747c2e8cc372c481c71c08a333568b7df2df2c5e481792dcc7b6d2704c0f0c071bee208378cc8ff64e481a78c5ea329e1fe9378c9020a8ce66eabcac1126c6580f6d11747a335751c5c502a6fa170bdb7e615d07920715a8b3f16c123ca80c700f0f6232a065fde25f8143c5cf13b05557d6dc502eebe56395251654f859202d24978b77a74d1e57c700dd4074a444619474ed92046fed6ab2ad64b3ce532405d4e3e534a876656e080f91f4ec5ee77a2dcdfc90238a8e3fd411dd23718a01db8295dc11232b69c3032197f0ecb9820fe382016611ed96b8fc914e7140980da7ab6cf37f678f8e06c7c792ad12ba69040c70301dc2037b78dbf2b9e381aab4005ab8fa205ac10208ca73daaac4c7fbe638146354254a7eb5aa7ac50102adfd497dfed6a02020ec7cad5fe5dc304076325cd751c0934b86281fbfcf02923166543b0c038cfd4375371500cd628108249a905644bdecc31c027e85cc7a19868deb8603b34203e54e87b13cc30119e1da56b296d15ce180f0a8292e5031f8d8a31c07a9ef84053333b0cf628054db59b933f3ddd3b0c0e566c50d9ec17fc138604ce7c850ad4046a3ab140f09d825785b28675b8603d4dd060697bbec7cf140f41c7f72e2ac40dc81260db8555086707afc07fd949a051412f42f62818501a02aa2366e4bd01ad713fb2c5230f2c618109111f29192f29b90311672fee128fbee4e180dc4339b461acbb5003dcf24d47fa432358202a2106d0b637cb6b30406e04e81559404525e812e4f4af54f197922fc0ab7591877a9919ffe0815d1e0bea7ce7ce4bd022a534f85d9a339458392073595252641234b702e36c8321ecd1a5cc80e5811b60a602c0b04176c1019102ff2559694ce9820059247105885af01da71bef5186e797982015e6752d0b576a18bf027465edbf68c105dcc8e581061029d5b635a39afc0800bb800467ffff7fffb80002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7714071972) (instOfNatNat (nat_lit 7714071972))) (@OfNat.ofNat Nat (nat_lit 7715248840) (instOfNatNat (nat_lit 7715248840))) (@OfNat.ofNat Nat (nat_lit 917111731724429636619103826684515108453229016609277043077133623576521053756604206124368047956117301229247535349699907250899841687714730212185178999687933864115578368055080845257094692873722359912815405885713391683995742467633202390252078797124272642841472443797224300932568793013052063933180083847602787448664487015162646742758457776850233301284486508198969177737656770228847183452458422266942087949450929372507058071299181532143921352424106442836692418259981978037088818717840338817821336556373809392957757608388748045732146851253627776903798504845121212458681663007442174640722053629695256691205227933941696936756109429883528564886858254051513612342640549703282665022489163021911389426656949105801308392649298613508881281904087373743000060977917208209570332448018293152668664348768316425437628156464143325614229783735106457494683859614493925432969425648278763164971799632037041865759614751073984861844571419526687451521511568360873762016981136303931298947848644692255428551690114089140116548637032526890238045049725541237923940440334710124625100268970744481158808560634334586959734711357639685017542873326735278420692709042100673907919256411178234203228684472352228220668846143463209514749858696811826108406179374847652550343083571540573003078160464965004360102648158153076357919905166277294802858485938404485357009881642687093111690770364910202742749537632670798690905972465221984063975138794213640794577854338106970437031005391107954849496985322330745579198574558509952124996433083382661791241239714953003039592539120281035240862358321011223955134198190128227575000599349024353231822702764634105414482605676692390089672578890615267275014948995188205132992381383977786422976074276436812800629941938902341281253845612697462005819776853521702682986869566255060023326945992100645782141662958767227433626437342622014246501179254737434522893593680385193851675252490235578926921737168090766351804771702452080960121162281001958404403623255269544690577376541043258779190304307261058598475265231608909735702113899624907526788944354318666508691693917012205025316575305730533358969485207198418521749652257165680429609182053783694605918353719974298379062903682414187429094422022693557119995963222386513982774510307418468143118574303143153061883724080848317850827807886908518248927587730349160913283942092931804386986299147774550191199820931253519267987495807176826130188731989328421931201156139357627553568673015943106475973496898932899201387299513433855634966423155360267821525315783404679148664279604630876834163242314257084505758621863405975671337965338559806328854636601493657500266349944763545512401975666410804637074414881349612949658287610028712559730513911611176096680762833909123829009770908221075163396161139084777562611419295047839022677838885306765838961309840643282803578172392954699061584696715297431066840215352419986193654288755284318267750323566403654050313963107859675390642555065317621694774732008063049300622146204295886671142802875452823734547991762040050036696820166751219133460304624029754546606837995102809923270808867760018702139125250410713064291897730165253925125599061139480853530234506993386040270722225451869974656028951010001251425834953753464734883261518001181921267015307234713610907317791255475535288528539429443882761560238212057313179187927050528943124756555855096870781432064686945079677933524943544171111084665177358274411580992428730299169394667008952773460304290589246512375209011142722561528141690143699738560129332197653512965963377935621898408868582336801487507680924107487576065) (instOfNatNat (nat_lit 917111731724429636619103826684515108453229016609277043077133623576521053756604206124368047956117301229247535349699907250899841687714730212185178999687933864115578368055080845257094692873722359912815405885713391683995742467633202390252078797124272642841472443797224300932568793013052063933180083847602787448664487015162646742758457776850233301284486508198969177737656770228847183452458422266942087949450929372507058071299181532143921352424106442836692418259981978037088818717840338817821336556373809392957757608388748045732146851253627776903798504845121212458681663007442174640722053629695256691205227933941696936756109429883528564886858254051513612342640549703282665022489163021911389426656949105801308392649298613508881281904087373743000060977917208209570332448018293152668664348768316425437628156464143325614229783735106457494683859614493925432969425648278763164971799632037041865759614751073984861844571419526687451521511568360873762016981136303931298947848644692255428551690114089140116548637032526890238045049725541237923940440334710124625100268970744481158808560634334586959734711357639685017542873326735278420692709042100673907919256411178234203228684472352228220668846143463209514749858696811826108406179374847652550343083571540573003078160464965004360102648158153076357919905166277294802858485938404485357009881642687093111690770364910202742749537632670798690905972465221984063975138794213640794577854338106970437031005391107954849496985322330745579198574558509952124996433083382661791241239714953003039592539120281035240862358321011223955134198190128227575000599349024353231822702764634105414482605676692390089672578890615267275014948995188205132992381383977786422976074276436812800629941938902341281253845612697462005819776853521702682986869566255060023326945992100645782141662958767227433626437342622014246501179254737434522893593680385193851675252490235578926921737168090766351804771702452080960121162281001958404403623255269544690577376541043258779190304307261058598475265231608909735702113899624907526788944354318666508691693917012205025316575305730533358969485207198418521749652257165680429609182053783694605918353719974298379062903682414187429094422022693557119995963222386513982774510307418468143118574303143153061883724080848317850827807886908518248927587730349160913283942092931804386986299147774550191199820931253519267987495807176826130188731989328421931201156139357627553568673015943106475973496898932899201387299513433855634966423155360267821525315783404679148664279604630876834163242314257084505758621863405975671337965338559806328854636601493657500266349944763545512401975666410804637074414881349612949658287610028712559730513911611176096680762833909123829009770908221075163396161139084777562611419295047839022677838885306765838961309840643282803578172392954699061584696715297431066840215352419986193654288755284318267750323566403654050313963107859675390642555065317621694774732008063049300622146204295886671142802875452823734547991762040050036696820166751219133460304624029754546606837995102809923270808867760018702139125250410713064291897730165253925125599061139480853530234506993386040270722225451869974656028951010001251425834953753464734883261518001181921267015307234713610907317791255475535288528539429443882761560238212057313179187927050528943124756555855096870781432064686945079677933524943544171111084665177358274411580992428730299169394667008952773460304290589246512375209011142722561528141690143699738560129332197653512965963377935621898408868582336801487507680924107487576065)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece289_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece289_q852_oai
