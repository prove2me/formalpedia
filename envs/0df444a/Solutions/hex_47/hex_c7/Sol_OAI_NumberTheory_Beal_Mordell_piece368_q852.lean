-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece368_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:01.714481+00:00
-- url     : https://prove2.me/submissions/99d94494-b620-48ba-828b-1948eff02be6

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
private theorem piece368_q852_oai : Chunk 11623693024 11626368328 :=
  certify 0xeeda3a3de514359e4c30076c8ecd6497dfa5d805acd4bd253a1c4dbd01c9f320b0772414891e380b3f4631af35821e8845010667ffdd41d8871d810005d0002d25b7e1a60ec01be346a4d00c7842ac6da605104f92580033ae4aff759690fb54900c5e22c905824b3c6402580e5ace40532669917211c079dcb1581fb1b19d132480a2b286bebba84dd3e64901a6c345b02aef611b19e5804a5132bf9f36a00ec064d095900cb24d280c2480316953231b971fb5ab1c05a092f5b5a14746e04328ae9a78d1bbb251140831fbb9c34c3e46f38602993aceafd19719e644702d64b3678d24d256048a03b575683c9404cd5ef1403b524208aeaa7d67a2281c7075bcfe94c1f01c102261565af4c1413a482030fa6c39de47681e3f0303eca16d3a27239b8205578fe04f6c7b32c3f007adec3c88b1c8e658201b81d13594997d7a3f01d01de99bb978941d806aefc1528c7a985ffe04d031dd687a34994886940e9a00e9f9fc5ef70c53e2ec4b01c12b2875031af9198203ead21aa0f6c9cc9171240d72a8245b4dd06876047d72514eaf7f374ec324092c40e8352d80809e809905f1961977f963d0335214b9259ab7d9d8061002f4ed8fde0be10c02fd1666f9d1065076006a5c03597abee2c3f033e88a23d0bc955ee21803d2c0eae33459f0ec05a9e87880b4e2df1df8e04c090ec3bf2047ee4027f0cc649d4ccf6f20802717496260699d5be4500351969fb4f9811b7e2c04ae56fa0efd4fc3838f5c0d1c71aa898a737975f90728488474daf014180a0c0d0a838b9582d8ff148603cdeddd6badb71d1471408859955071cf9c6b6a2807e09a2a20017a6c0e158f4c0b0d336ae5998781c7d00121000287621e5f16e6146add832c068250dab6702151f1f8268063a5511b3129a090231c046aa56fe6ffa566fba6480c411fff32745b3e07c501152c757ddde2355f28a068b96caef36abe20f11402d6b1b23d4c84aa0386054c5aa739e150364f405af0e61071a6a7def2281a6c993ae683479d8fc02238aa2e7d2d781a608019cdece6e21a3e506c50128a4989f53128ad5f807d0e8c9283fb91d6fc0368b1862e8a946c9fba4814f9a0fae1e2c75aec0c5be3fe2dd5a5190d8600575f4c72dd6721bb00309299826c7167dd8009dd1a03d4ee81e1b04a3d501334285aa51a58db7a5a6f63c0447729fd249819d90024d45378dc230071ffa0a4ce7afe30a85bf01093ea3ab17c98355b299a060d1ab0d5fde19c79040254eede1dbaaba8df59cb9ec80f49fe778755c80dbd337b72616b761d238999601dc8e5f3373524d408009080012a1649a66dfaededff5896019fbd6b6b70c948ba81cb018115de0d6a264ca79238073ea0e76c3a5d3a79532c0fea9932ef4731621808e022d7c0237c959fd63b14059174d73262e26778e79605730991aec915e9fba470072ba7e43a82445156180e4e321ffbdf46d2841021f7bddd5b815d033909204665a527b90744dce91403f83f71c97b511f5d48e07b39d8b2a878b4303f0023136d7cd153bb5af8a05660e4d3be1dbc8b0914030a39b9debf06dfca080eca84d3f6975ed5a30c08008f800518000d8000880003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11623693024) (instOfNatNat (nat_lit 11623693024))) (@OfNat.ofNat Nat (nat_lit 11626368328) (instOfNatNat (nat_lit 11626368328))) (@OfNat.ofNat Nat (nat_lit 11434305562721471646095325065979894509420142526031469376074632489414551972361937859765331517049738116550735550706201423065219294252520345169333730757581686409904802227723617213494972440526665035178453487041056211698882635445928033997543978505648619017807638634501335297636815134319301043454623662324167058719418660800282871267651175107180453409157364243787900713166894184401149358524826412270535029450622177322335949103109066935190401300012827420895609732428939248032877112948136130447930192446096276521554543757391681446389834716197086037924621300493441075433217345011592103947535961123396747875966325162535087697776011130774257935532140687153013406654588909274193944065757827706759751038137828959059315186222782722067467765348067713489845745119742527084534085520875179192187320184531620352990777705995303473745269607708676817705409011531221277874867595749997411424746435287711316570870595250483954856432691068193498613647015824370936690199694903234063841998146069874400375570906128091939881046737058767160184673583398910959792158815437123297591094718319000757676650029316457426770314632992839919494368432498528805726377763185688328877438667728958863073757059972853510285826830965917401952400225068805081809001821229430077952153968150861456156533307314800701742864699257084475181316927928437849168615917833844895645575253415688307567890597542659585007343448341290813690320597624665155076292870024287780572644223789731037732897920218358127207900043617529420826649246339699095552574559045474413221241504413153680761424633216263857639951728357816145301099968025160406655051393556207834852775394707976444868220351180369492265490217655215675642905256361364394809729868945319339233698596510464499989140016697543865976587648923279186533345051654601066963797232210214484504134607032088330711727754230997561399944372860096486396151035782291079912045431836373747990137471971945810119073156000726140493198701167382755969640127399363240854310032371038805602594103172589686028621400732013110144920454673119026107075532420773611530787076745031292162691553721481956774805376655400866405662215511917311510211070484673634992248678635055711942236799041152080614791625071399109482656863971018834407922625151890580949645029237730499242121493798066805037384726824310448907494658712825051611353717036420825775246876292468875889392531058559571300435644983691647071510006611647640980673419922319115997436335132212403393890045875094649184845875889798905800109952800494276349191842634065853445103953161779702670551669366441432085901533462404513625768179767148610636524706627797576820813397855515059219632981842241020800476511884682243234920657223679097338570628501277462916272496458631688986618817817861908719030943365993719879809382498881882942305776003292560383929012603468513312574424401266081794) (instOfNatNat (nat_lit 11434305562721471646095325065979894509420142526031469376074632489414551972361937859765331517049738116550735550706201423065219294252520345169333730757581686409904802227723617213494972440526665035178453487041056211698882635445928033997543978505648619017807638634501335297636815134319301043454623662324167058719418660800282871267651175107180453409157364243787900713166894184401149358524826412270535029450622177322335949103109066935190401300012827420895609732428939248032877112948136130447930192446096276521554543757391681446389834716197086037924621300493441075433217345011592103947535961123396747875966325162535087697776011130774257935532140687153013406654588909274193944065757827706759751038137828959059315186222782722067467765348067713489845745119742527084534085520875179192187320184531620352990777705995303473745269607708676817705409011531221277874867595749997411424746435287711316570870595250483954856432691068193498613647015824370936690199694903234063841998146069874400375570906128091939881046737058767160184673583398910959792158815437123297591094718319000757676650029316457426770314632992839919494368432498528805726377763185688328877438667728958863073757059972853510285826830965917401952400225068805081809001821229430077952153968150861456156533307314800701742864699257084475181316927928437849168615917833844895645575253415688307567890597542659585007343448341290813690320597624665155076292870024287780572644223789731037732897920218358127207900043617529420826649246339699095552574559045474413221241504413153680761424633216263857639951728357816145301099968025160406655051393556207834852775394707976444868220351180369492265490217655215675642905256361364394809729868945319339233698596510464499989140016697543865976587648923279186533345051654601066963797232210214484504134607032088330711727754230997561399944372860096486396151035782291079912045431836373747990137471971945810119073156000726140493198701167382755969640127399363240854310032371038805602594103172589686028621400732013110144920454673119026107075532420773611530787076745031292162691553721481956774805376655400866405662215511917311510211070484673634992248678635055711942236799041152080614791625071399109482656863971018834407922625151890580949645029237730499242121493798066805037384726824310448907494658712825051611353717036420825775246876292468875889392531058559571300435644983691647071510006611647640980673419922319115997436335132212403393890045875094649184845875889798905800109952800494276349191842634065853445103953161779702670551669366441432085901533462404513625768179767148610636524706627797576820813397855515059219632981842241020800476511884682243234920657223679097338570628501277462916272496458631688986618817817861908719030943365993719879809382498881882942305776003292560383929012603468513312574424401266081794)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece368_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece368_q852_oai
