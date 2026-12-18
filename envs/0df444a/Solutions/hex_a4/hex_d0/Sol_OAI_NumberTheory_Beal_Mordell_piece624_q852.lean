-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece624_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:55.943652+00:00
-- url     : https://prove2.me/submissions/108ab922-4573-41fc-b141-779f50b8b55e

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
private theorem piece624_q852_oai : Chunk 33928709304 33955650560 :=
  certify 0x1800067fffef8c435c6a2ce9a6f97d960682f96d9b435fe64e7140c0c7182b32e35ae0a18e0165156768ca90f43b0338b949009b53c330cd92008658ff714cf5351b3140c5cb1d601f6eb3d760400153ffff0cb622083aa191a0a584b00badc17f5126e39462c658016496fb0c2931caec092774371100e5380362800c47d8751bbb79564100aff36b190ca6eab0a181bab9ad11f3e7f278c100d108a4d95226313a618070d065352bd0888a4103e08ea56db7ac9ca8e992008a8c534b23c3ed408002a7fffd8be9ece38d5832dc83a480278ee6224b5a35708b1c0d1ec86eda6d60fcd6a281c212a46a905d111cfc0afba100e1e0e4447605fe812f1d579ddd2bc3034122f6cd098a58b46d79a013c13f4cb42b2fef94302000adffff42fe75bb8a087c51f0a920651fa57752d46f76ef6cb033a4a5d3bf7d74a07c365807a21a72d8e2f52f270c0c9e0f7196ac48047cd6481b6899d33719dd5dd67c903d8831a00e5536032b392032b9dc1df877da5a1c303b3775ae5cb0b4603e180a93038afb17b273bd0114d3512fcc6410b7a044ff69c3c9b4b047bf0317f6a9ac81496d4df818519e05a406c1fe500c900c1c64d283d1a2297a060301018080c0c0602030101807c0420287a4c620ec08002b7fffdfdbef9ffe90dc2201e2481d3b6dec35097447cfc0e419a9530f9d9addd8605be74d5bc89106c82714035e83b406a68d58a96281b45f01c14c63d9405672c039419246288424024ff9601f7b62c593aa02ebbf033205dd66686c6a62e392054433dab13328c35385cb00ce0e8e16b25d4c5c806581c8709f7599a87de3d004df70c7198f77f1d8054f2b78532865ab902000b1ffff3024517d3f571fb5fb9e58138aad3d108cd4121afc9039af45a5a9000fb4698a070c7d72dbbf2353641140b4a18364f922ba90a2281bd301d700407bd62af1c0f3764fc0bbc4b6943b8e06e6bad181b3b0846b9470086f4c5fc26d1b4fb8e38008385066851f42ebd00a5aa297b191a9b25f8180c0c06060300f7aea8b7b7e0b22f82040016bfffe0a588ceb30ed72e1f7140ded5d0d9d85b16237e01d81d242e48161b23040e41d8139d2f4f7527860400173fffe2a02fdb1fe63221b45b240d9678e7cf42870ec538e0697d563380021f657b7240c0a9d22704e112a1058e063d5ecc86885a1ced3140d68394c834b6a11fc6281b47dee5826751e21fb1c0d97a3b42ce4b4e857860708cbc3f9ac5ded1bf00b67e514a93bb997c78a01fa1202933e6eb4307140dd250a92cbb9b16be86007aaf949b0e76bcb3c3012a50536f2584db65f819a57706fd477ea75dc503640dae6113ac5d1ae18180c0800307fffbc12beb496171c9a86080c2acd46498ca8c3c5b1c0cef26ecb4d1c9e853ae481703c40eddf37e6af6b1c028f8434867c6bcb528604fcd2b43292ddf55b71405e5a6a21f085d06ea22805ae677d39644989310c0d26a3891086e89cfb7e4802f9a9e87b1c973282c502000c5fffee1f09b65db8ab9ab6b5e58046e759ba14ef566fdb49000e136de50430f36061819401172e63bb5b2d511c080033800277fffd7fff180002800008000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 33928709304) (instOfNatNat (nat_lit 33928709304))) (@OfNat.ofNat Nat (nat_lit 33955650560) (instOfNatNat (nat_lit 33955650560))) (@OfNat.ofNat Nat (nat_lit 3712389274871195087624157532855941451801855646986695497570471963808056034139327373262171971644307165947108463226894428099848048283660097079948603368479431193728627812217484549089215675960604547769653126816468327249391304618191453467466546851069543288171637860017617298226262166725711066633095440763676832260199176415940661022038379187949707359203176594237952094758738526240528395252998599582765829803350395221709591138011048374578933427701148773345603626650629875100510459992594811303419796814345261340034552110190650641761826932471068461209908713504350481695748554207960486167671898106565347483418438248936088594345420779217982398180348589057237098876060674330524873346013403443573935767050430629923124363544582993537419928306491744581765562456962704666284808696725978793449210968195449909858727038633524978284787108473989139321575808022392128438045879684986556426751890381584909754717996672998842313566269603116288036225079724580156798348476623895491955788032596397911133394596242142993161220057481508580233898890782364276483355331136388061161121384971382503698662271902266480974446150086914487429499849449597633547208812918315830155109328108423535229265842439282545777244160383920440143427606201339051436519553427409042439822830955715447777163870217901910857179993699422087131380229187100544299161929733801133282988609476591046325076417766785731000820935618525100887153806498403450672684735308675701307991038042690936552350279581392113065994662314808605252517363955679354334809999657442685517233631247234988448713032892508884949680539544442492800084713106229173597718524450361344007698135831489280853589258369158386546998249005141468693925296677025932285354603840750706379219349059031585593971213468880679424560083729977010702321084387198189975896462782760995466071165256521393630828232059625128311294294958061867263693634474247590938732867169451546492776345259486727003993122559054458803099627305089573028730255983927204651699130702895739601693202865156174609606927716860738936200944411936582147770725328926938229827800533898662889594523336099433162560551515420195112036707570812834819231776455680052509494243426252825689825934583825497999781697591409264978045293835944613295944001280412848453253332325349124638321211381816897722210023321783439976468318375859024631211710593656203205008280770568915680883635361354087531241722209189982080642069975929797023041151728071058986363827852470153049717827940247114774136827204497006430970890436826582709009231371860783396214420308365762294708158131559930696632216727905196428353620418606961697647746789036068881965432682596521213457006046299347584524060733551245471417564193386376822152643922346545287645969796478182146396944454096464352259312639806590752499751615708825994100210207833151753704439816) (instOfNatNat (nat_lit 3712389274871195087624157532855941451801855646986695497570471963808056034139327373262171971644307165947108463226894428099848048283660097079948603368479431193728627812217484549089215675960604547769653126816468327249391304618191453467466546851069543288171637860017617298226262166725711066633095440763676832260199176415940661022038379187949707359203176594237952094758738526240528395252998599582765829803350395221709591138011048374578933427701148773345603626650629875100510459992594811303419796814345261340034552110190650641761826932471068461209908713504350481695748554207960486167671898106565347483418438248936088594345420779217982398180348589057237098876060674330524873346013403443573935767050430629923124363544582993537419928306491744581765562456962704666284808696725978793449210968195449909858727038633524978284787108473989139321575808022392128438045879684986556426751890381584909754717996672998842313566269603116288036225079724580156798348476623895491955788032596397911133394596242142993161220057481508580233898890782364276483355331136388061161121384971382503698662271902266480974446150086914487429499849449597633547208812918315830155109328108423535229265842439282545777244160383920440143427606201339051436519553427409042439822830955715447777163870217901910857179993699422087131380229187100544299161929733801133282988609476591046325076417766785731000820935618525100887153806498403450672684735308675701307991038042690936552350279581392113065994662314808605252517363955679354334809999657442685517233631247234988448713032892508884949680539544442492800084713106229173597718524450361344007698135831489280853589258369158386546998249005141468693925296677025932285354603840750706379219349059031585593971213468880679424560083729977010702321084387198189975896462782760995466071165256521393630828232059625128311294294958061867263693634474247590938732867169451546492776345259486727003993122559054458803099627305089573028730255983927204651699130702895739601693202865156174609606927716860738936200944411936582147770725328926938229827800533898662889594523336099433162560551515420195112036707570812834819231776455680052509494243426252825689825934583825497999781697591409264978045293835944613295944001280412848453253332325349124638321211381816897722210023321783439976468318375859024631211710593656203205008280770568915680883635361354087531241722209189982080642069975929797023041151728071058986363827852470153049717827940247114774136827204497006430970890436826582709009231371860783396214420308365762294708158131559930696632216727905196428353620418606961697647746789036068881965432682596521213457006046299347584524060733551245471417564193386376822152643922346545287645969796478182146396944454096464352259312639806590752499751615708825994100210207833151753704439816)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece624_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece624_q852_oai
