-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece568_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:02.54891+00:00
-- url     : https://prove2.me/submissions/1af63378-a10a-41a2-b077-73a207fd769b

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
private theorem piece568_q852_oai : Chunk 26918251420 26930879140 :=
  certify 0x991e5a28e55a1357bb7240506007193453488b1c294017cf00b5864e6b92bde64468a040011400060091980b155ce47938f240c2ab3be4dd04a183a68e05375849f075456fc71c70198e33108dd78397988a070aacd1a245cd0cbf4302271a737b5f8b7ebe820094b840e7c357e94c6f2403fdffe33d30245e7b507dbec80ef5dc25bbf076c38fb04efd3eb581516522579a018fd52698035c52bfc3009f4bdaee144a7c84cbd8d5b201c3dc5dce135758e3b263e5caa44223e7515f9600851ae7db3c523f9c95fc7540c0344fe6aab911a7300085000175c4afe323847289cb51c034847e282d3376c9a0296027a329c369288ddc7cdcb031f7dfdfd51e3af27a1805c6b0fd5db92457d50c00576aba4ad4afb66d2280f0bd1a68d6f7efa8d0c0c0c216a5888083927e01b1c1c5d00d2fb040c300c3e10f1405780e67820703a209d31cb36ce4023cf319c313b64c7b38e07bf6c7a104aaaf00678228d781004d368d19a002ff4d8e4a7c928e59a67ad703e3574070ece7569e964cced13a4d5dffc534b00b1e11f8f46d713f6510aaab8052d764e9884ba4dbb5c4955598a03d3427e0103a45c33baa2a525eb74f017ab61fec4e5e61b057b0c9f5f3ddb3d311b34045e066a07071bdcd9e2803a47aa5148a53a933a0934c09be94dac7e205db4002040004f7aaae53b8bc160f9232408003f80007874ede01a78167c775696004a4a763bf14a33dc3d2404ec5309e635ba81f6e996024f54b6ffef52eee36524056c13ce1461e07d11964805fd0a0a85313c7f2d45022a8d0ffbbc333a31a18152a1f977d715ae4810c013fbee272f620769e808e5720d7e087337aac5019784d533cbda5a72077fcec7de9991624f4008c3461336e92fa7aca9600ed454f588e93714f403039edea4c5a03d5e810ea978c22009ccc0d699c39adbc89fdce080646350d250aee7b3848fbd5c0719785052ff9d55c7b60493d3b3c8c26e4d51c033541a8557299ab0286019605d91555dc1cc20f5ced64056345dbd0bd7c9a781c0821eed139a0e1c6c900faf30e805416550ce02d26b8021388b029c7230f02d08b43b806872a7a00ba4b7cd04f0995c1e575530377a4c4798c9977338cc3991eeeac462fc028d6a4150d56415e3a5762ae01f48f4bf8b863ad3c50602830141810007b0000ba091821ffa045764e94900550921b32436e20e3d92048b7204a2f86fc665f140c2556d3bb10e0ecf5860025d7b040845e412304020447202b99cd13c8399600d3780608da276d6bf000f5ea1d8afe5346f0f50daa012eeeb1dc0a4996e3d2d595df491de8dac5764800a5be23f3169b4384e733c01d3cc66c58ab58750007900008282dc40526e1f5384f1c0a9cf36bf615552b9e80bfa3e763c9b6fbc450c014aa9058efe815616eb32a60680e8c9d18c2444e3d8003a800098000a8000280005800038000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26918251420) (instOfNatNat (nat_lit 26918251420))) (@OfNat.ofNat Nat (nat_lit 26930879140) (instOfNatNat (nat_lit 26930879140))) (@OfNat.ofNat Nat (nat_lit 221999401854699617162048368900846240675306157014208531344991974123077509234191906924467368513005719144979834955551663288080759805707091988045079622157963274917727836015078934198489534566572628680682620281969947723659151666494071922389009761227962392471847154361865785218081142657116761249601886821157195049446983697446832257693367998884350229927723681230756337509146847941685620946360114149435814617012911575158238899534188699208733538687519816961086316199773176417501045185362663067577459615576823890331781729835715367349094204869482534871033298933931755294035358943380359604050970779047915767688988888504707695870674816578055171594658654069347198412377539169547326300658393665983848390158237514514385352441567538961004404493110285029253797944218720650554610324713292756637174339989934900016316384966858630621578712499062388643899577111313987280114899776755895869981188491349114487517940134394219001858594897450102806325916993101022421673215582159389135551835521842730370258458150474304123780209578212071206738235141024622430001873978272421882303956975722775638876574847747951832121678727804085409805396861978324568275721762988260951282330269247767870312040231924641571867866439767496282513018943963115273102203777327576862100807133417961128736353434780114820488223190266991701556918636903838085315341012648671615137285325378701298967690013936017957239412918824425967172134255494240376311846627623156096602012844729241928376849299949199613417293561626156211253814725883268500782373833029358076551811768190308084789871673733899350331289810454730169459311886074691528731097247161976051596135724730377746359728920305488906972373685427245528150080925179614005315631196777621986596361403982763943636080436887362544723529278923856409590836991918156755457348392526074516912589459139656894798008065778432936836174167718809371009570679563912679391383710981931965041915894581461365205772717918854236904447527957802838762371836589806067512301118684493957759866938751496191177407122749656263145932690144670488536304976297916416355246946965423488272594129988130585185850068129630186377522897315598435395071932981910984310279749729220996094438779415934226912078738649796008998774981550257942550444360938539319497623844526421289539862412551083982911649511168274375405904660909894919297987094197102715071852259603920129765278098466004881685711628737919919090910200006223557170418121318718106067449476323506115882727040505205272181141618281305466214573618273701081908606568479547452265660337849294130542033351546327531526) (instOfNatNat (nat_lit 221999401854699617162048368900846240675306157014208531344991974123077509234191906924467368513005719144979834955551663288080759805707091988045079622157963274917727836015078934198489534566572628680682620281969947723659151666494071922389009761227962392471847154361865785218081142657116761249601886821157195049446983697446832257693367998884350229927723681230756337509146847941685620946360114149435814617012911575158238899534188699208733538687519816961086316199773176417501045185362663067577459615576823890331781729835715367349094204869482534871033298933931755294035358943380359604050970779047915767688988888504707695870674816578055171594658654069347198412377539169547326300658393665983848390158237514514385352441567538961004404493110285029253797944218720650554610324713292756637174339989934900016316384966858630621578712499062388643899577111313987280114899776755895869981188491349114487517940134394219001858594897450102806325916993101022421673215582159389135551835521842730370258458150474304123780209578212071206738235141024622430001873978272421882303956975722775638876574847747951832121678727804085409805396861978324568275721762988260951282330269247767870312040231924641571867866439767496282513018943963115273102203777327576862100807133417961128736353434780114820488223190266991701556918636903838085315341012648671615137285325378701298967690013936017957239412918824425967172134255494240376311846627623156096602012844729241928376849299949199613417293561626156211253814725883268500782373833029358076551811768190308084789871673733899350331289810454730169459311886074691528731097247161976051596135724730377746359728920305488906972373685427245528150080925179614005315631196777621986596361403982763943636080436887362544723529278923856409590836991918156755457348392526074516912589459139656894798008065778432936836174167718809371009570679563912679391383710981931965041915894581461365205772717918854236904447527957802838762371836589806067512301118684493957759866938751496191177407122749656263145932690144670488536304976297916416355246946965423488272594129988130585185850068129630186377522897315598435395071932981910984310279749729220996094438779415934226912078738649796008998774981550257942550444360938539319497623844526421289539862412551083982911649511168274375405904660909894919297987094197102715071852259603920129765278098466004881685711628737919919090910200006223557170418121318718106067449476323506115882727040505205272181141618281305466214573618273701081908606568479547452265660337849294130542033351546327531526)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece568_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece568_q852_oai
