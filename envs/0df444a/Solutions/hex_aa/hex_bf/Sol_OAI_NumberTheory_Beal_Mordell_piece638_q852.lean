-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece638_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:10.885324+00:00
-- url     : https://prove2.me/submissions/e64a116a-63a7-43f3-9c67-821dce38e8c6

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
private theorem piece638_q852_oai : Chunk 34430954433 34482000000 :=
  certify 0xc00104000fc000fc000f4000f4000ec000e4000dc000dc000d4000d4000cc000c4000bc000bc000b495935d48d8242094ac7004c83ee7b848c198a8b6581b6f07575ac14fb81eec901429d13f6e184fdc7a8a01bbc11bd9a6c34e7fdccb000f045fbea9bbf9ef5692066d9581856081a9d29c4b0378546b0140e81fa25a3810004d0002bc0dab3578815d05750c0c0800e3c6a2587cc177e68158290d632a118da37c500f56f582493f42386d8a007d10e5a1c6e8665934702000b20004cb1f5125f49dc6d076d29a0283014180a0c01a078cdd9e6a6fb06f596048e8bd49ec41a873d1470300d9f5a94332b8f7ce3807c65e6aff61a99bb091c03a0352926e5c8e668a28028e57cc3eb50daf8551c032418d33eb2ee27bde28076a3ef9005b969ba671c0919d1e75f4f3a647a08028a368fc7a4ac846d11c08002f800123c2185181740d9bf0f8e011170ac9e093a8f32c30010f2aac590086d2a18a0135de8d83587487c451403ee43a426873271166280cde9b185ea69d65e9c502000ca00045014526347374c2eb6a381ada63340fcb7601ef51c02af0f18ad2b5dc40ba8e00defe5e27832627d67f24035a29167985f2d4a2e8e0283014180a0c0d9aa146d22ff44f56a28062cf8a57335edb42151c03897f7efa9650ffaa0809bfc40ca949b2b14c100fe206d432a2299b81bdf98a6e983e0614fc08664948197dbc89a7e013ac8754d26c1f83d0401785181577f5ecc760656e9d0f413ff7daff140800338000f0944d0acb5095f1959196047f8c48b4dada10de8c7018934993b7c873f25f81a04b67dcc0345474e45030c7c0fca62d05858659201c0a49da26b5e8e6f71401e02b805403e8c35c860654e1c70c9d62823d04006207222967e2161a081000690001c914dcd383aa53fd88d1c0e75657dcf9625b0e69648071cfa362391e5b699d1c05333c99b7d47e5ccefa48021ecf80868533032cd1c032f05b90d268cdc4c58e0035b09f430199e006d1400c89e9f1c30bd9a21e2806e0bd0a3f14097d9551c0e3d13e3f6541d31a4e280a0c0e2659054112c525c800be26ba743b2ccc0f8c3df2dbb8d9e0d7e01d6bae717f9a14d40818156dda536c70e7e04965bfd2cf9c2f5f3f02f0b511ae61bdf005f80425c7a53427716b74102000d200037c81bf2ac73e9cbab2f25803b409ee9d8481c42ac5006755a05ed79168abf8a04469b6456bcf054a6f140c368bb9b32ecf8646080b65c0fc4aeb5e7d11dfcd0135f52c0319a0b91782017179b16f89796f702acb03b5ff209ae4c5250fdd920429f18e2f2ac13dd45b2400ed14e7a2b87ca5c807f1f6976341a610efc01b6b15d88af88af7607cfc325ef3b1d9ebb02000d20002c0eee070952ea040127920257d7226836d2bd8fef4b00f4108b9d21cace01aa92017f7324019ccb70db74700a4502f6bfbe1e6949a381d45c685e4836492e9f1c09e0e7aeeb6fed0b23a281c1436682f3865d9cc1036ec7c0af65ffc2978207ece58abb5eb7a53b0011c8259fbf001527a071b0bd2b2818fe6cf4016f07025b1338209a0804cc9c6fccb3d25f3d0058834ddf0ad8a016599200d0fd1e9b3130a14711402a03330f96858f2de9920ea819b6d03174206b0fa000d20002b4b6a901e32b440f3699200ca16e3699c4caff33140310bbb2999bc296fa08034ee205cb004eef4f0c0f4791d298ce33e5bea6480e55c5ed3efc3ddbbd01f448079ac41d019de180452b27e90832855d831c0c7c43c1832b27995e80540bcf9a28d642b9011b131c78547c61b8073b8114710f75c51e34cd000459f7bf09fae671f953931b8c7cef6e7e07794403e9de9951b82e9d75f40019c0004b977cd142f9f3dc147d240800328002a8001a8000680005800038000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34430954433) (instOfNatNat (nat_lit 34430954433))) (@OfNat.ofNat Nat (nat_lit 34482000000) (instOfNatNat (nat_lit 34482000000))) (@OfNat.ofNat Nat (nat_lit 1755267118797954952233348821998784398090839447974032544114111498001297302415583288911199773428590158659666441628723047818140354699881177508720752485389954152429749817488375796289953113955190021709324829163556470522953820903528695114431709231429055877399661475690545182912759108882873612885063296227622658886398716701215922789376991375317453810508619628845090625339741104779523273629663497334103952319614919481826954233215362406460565080109300993642553393811893983378128648381008574011321572186744669087522030618364816521609211818862717457721033308004089709852343250828054697185998825481611171159098419590779223840487613211990592607498800943879882484687734039409783552318853345180886403786830184292240981354892830272421115216167263705252422740739278039109715551842505890797751465026754155829967975079973399785758100775179248740727576309046730556279169655023836536389290790267602628565929779490413820675006571786938874310383338081131123958890358082833703345422563441205301537466904981738768348252213101253904258035150262733818823969347793503648305792331465756020888330003160846497293991504256867402147304615884387448742954433775718424628818468622175972219194081361927499662120427145623917036360242964442433654147428006719694677180200236895960282519248632715145407258956799936353187383789693780152005519885911637568760780450170421665619281960112650916960000392719489166067551532101012078047832049039355514211378898463519876900446393367485059613608956971758615989814758239570769805612984890174694420541365383876446325857271891039092781861640700919652436293648840246569294982552555825968486696009243955464063145092906667748707852398382041462707645863085888260020539105559096004080511057229390248301918467923450072887376158005419983010967946386765608387959077283898032287558918620623813802249077535745781662174636218308593484489762012531754625745979343788003375541827290840879699635497290314245762373895841536549728634451862193110852897163883853838746597023402596817087256900033463707289776964600036627491064974824550392759492541980324213297301059197607151761792397867795520802164971400880529483829279530646933177863461513723437022202100434847985323136508317281094008221569678911049392535612486533913110334759616501389327005815268196024837872680476277279168381106569513274859692095052210698618017049491246277713506773031251524881857526635156789268742134864258702462410400032261502670153003282336687670449739855588791411048737420745644196295091258333514797946965281746680655674754004347094881067490209987466567031009658662535037932711414111909915502131808390734543874377115547345516758410261670783741590698585823913532999133314540504065832962354282076286368081980475400437867155177014052109589822767439773400254703629692235494926875255731032923343531286308813864852119426108947920208622317073242196039930002131580981326296372931462677796345637390531466660641501806478375331198011580350661989993131906536549745129416332734330301741626020848858405320009581230699950711678505002673339719858627978364913438385960913202297336785817042700617147398079465929528444659470847456420216240812417534993411133770287248988494409846287854930011352850809801703417065185323594756619590187861016643689390539074762628347079902280562955099177195098540205950198190751060111738574779556460757000) (instOfNatNat (nat_lit 1755267118797954952233348821998784398090839447974032544114111498001297302415583288911199773428590158659666441628723047818140354699881177508720752485389954152429749817488375796289953113955190021709324829163556470522953820903528695114431709231429055877399661475690545182912759108882873612885063296227622658886398716701215922789376991375317453810508619628845090625339741104779523273629663497334103952319614919481826954233215362406460565080109300993642553393811893983378128648381008574011321572186744669087522030618364816521609211818862717457721033308004089709852343250828054697185998825481611171159098419590779223840487613211990592607498800943879882484687734039409783552318853345180886403786830184292240981354892830272421115216167263705252422740739278039109715551842505890797751465026754155829967975079973399785758100775179248740727576309046730556279169655023836536389290790267602628565929779490413820675006571786938874310383338081131123958890358082833703345422563441205301537466904981738768348252213101253904258035150262733818823969347793503648305792331465756020888330003160846497293991504256867402147304615884387448742954433775718424628818468622175972219194081361927499662120427145623917036360242964442433654147428006719694677180200236895960282519248632715145407258956799936353187383789693780152005519885911637568760780450170421665619281960112650916960000392719489166067551532101012078047832049039355514211378898463519876900446393367485059613608956971758615989814758239570769805612984890174694420541365383876446325857271891039092781861640700919652436293648840246569294982552555825968486696009243955464063145092906667748707852398382041462707645863085888260020539105559096004080511057229390248301918467923450072887376158005419983010967946386765608387959077283898032287558918620623813802249077535745781662174636218308593484489762012531754625745979343788003375541827290840879699635497290314245762373895841536549728634451862193110852897163883853838746597023402596817087256900033463707289776964600036627491064974824550392759492541980324213297301059197607151761792397867795520802164971400880529483829279530646933177863461513723437022202100434847985323136508317281094008221569678911049392535612486533913110334759616501389327005815268196024837872680476277279168381106569513274859692095052210698618017049491246277713506773031251524881857526635156789268742134864258702462410400032261502670153003282336687670449739855588791411048737420745644196295091258333514797946965281746680655674754004347094881067490209987466567031009658662535037932711414111909915502131808390734543874377115547345516758410261670783741590698585823913532999133314540504065832962354282076286368081980475400437867155177014052109589822767439773400254703629692235494926875255731032923343531286308813864852119426108947920208622317073242196039930002131580981326296372931462677796345637390531466660641501806478375331198011580350661989993131906536549745129416332734330301741626020848858405320009581230699950711678505002673339719858627978364913438385960913202297336785817042700617147398079465929528444659470847456420216240812417534993411133770287248988494409846287854930011352850809801703417065185323594756619590187861016643689390539074762628347079902280562955099177195098540205950198190751060111738574779556460757000)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece638_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece638_q852_oai
