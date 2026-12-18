-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece235_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:48.439232+00:00
-- url     : https://prove2.me/submissions/af402228-0b4d-4fb5-9002-29d0162940c9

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
private theorem piece235_q852_oai : Chunk 7563775232 7564358980 :=
  certify 0x2a0be1ab19a560d44b53bb4c0b903f3ceee5cc5dc7a734fc98807f815eab0473c0a269e79efd05616df2f81777c57f9111ab1cd34032843cea82188f7a60816eb45e8c15aef7c6e4b2c0945d1de3eb041fab28606f6db4f2f4b5c8a0bed2402309a4a8a8561d737e046217df7b76b6fbbd0dcb00e37f258fb7d6d72810267806001789c7e4a2b4ebf3e7bb1fae38ba1bcc920276458525b6a85991df247540a36917c7e9ec5dc806f5c63d44db5f9504084411a0b25c5e8d7601c8e9b88df002271f514096fcb9b2120c7da71b8f513e4b6300ee0691c0e19201e11870b55760208d52f07efd2b63881045540799de7c7bff9d87591bad13c632831341c50129f0ea25dd8a9635e859a07a3d70cfcad82ee310f296cfebfb897262b9a0036dcd7c91b4c7b26c30129aca57dcf5f0dfe45c7a2002614c6211aa36c8dac1862852099658602139493e1cdb1d0580277bf640beb19fd2c3d8187b90c53475f5d2e54f41015f4cacf23cd00e6467b60bb204262b976dde981b6f339acfc1a5ff86077a02774dd8fa369aebc40d9435408cc4fa38f77be96dd6d2411c3f73191738b14053db15ef191a9785e80ac0e60bfa60ab63243ccd00d9a12d0dc9518e02e45780d09f88f7c30139adf9c9ff1982dc2f41716d808cc628f86119c638fd4710dd34a637a0b8b8067806c2a55c1aa4cb7c5ef8e59d1dbdb55e8e781bdfc2d42b4754925e91c0e331ee930497af1de80930880e2fc949780234a635c08e60a0ce8865c96dd2a9d79886fc0a89d5c7c4f01afc3e685bd5d7666f978be5ed282f2270c03e66b11cc94d6776e4c3a9ce3bf501cd2401493d591bf666de46081ab0486313e7f6adc04bc311778f4dba8ac53fe881526d40dce4ceccb753ac1327b707d58f39fe680f2e86d3a300ab042be851b1b64b3149e8e063b1a473682dd929b5ae526a7f61648e061ec548aa96a66ae8c3013cae2a3c6fc771cc0d241aa05111a37a5f21acd384daaac8efc9a4e86702481bf3edf7a95d4bb14323572d90c8815c816a6196caa09756d3f6efaabd8bd39139a062fe891c4b630bcd5040c7e8c0fefb365580d029493b7b03563178bc4366c9b5f5e6d4966b77b1949379a112bf1ae01362bf5c44e91536f75c8bd20d6a03beff830d16f463d4a7dac90aa67489a374efb2b43fff9ae68002dc48f76aeab0be1a3c995810125a378f6ebf68314e4c5bdf0a342b9540e74b059da6a28198b4213ecc9a9df700fa448fd06ba21e481c597fa52a3e9b3b290c0eec7a0b8097f46374e8e74af294a46d07123fe76782bfab096b9092fc03b8522ba6eb6b80f5ee10e7da2bacbbc0599edbfd8df6097dff9f06c028e1aa387abfdcb0a11ccb1c71656e9b9a2a381c785872c29a4bb2bfd6b118cd532b6f008fe8ca0dc98d45388ffdf774b5192ced28204db5a6e228267aeb101db305bcaa5a1a680b52017bc5d4350f930c0d097ace8b2bba704b14a18af40be198663a288629f81e8b0df2aa5ba53ae5286d6e956b8060b768daee96bbbec4c8e4687f51138880a6c08ca77ba50209f3346266a3ca040edd3d67132e207288060b768daee96bb5bef1c5d9323399a8a62c508fc0271171c54af8cc50ca670e5059eb8d8a06683664628284167eba5be82b3f5bc9960011ed7eb4c9d082cf7140ffc19867076eed257e067e81c2c305700599e4d98b66cfa826e69fc1e05415c53f61dfecd485f054ad2726a5ad70085c3dfb351b2edb77b6990ca84edbbadc97ccd1f94db66179853329cd31d492c8421775f09934a48dcf00e14ac09331b161adbec668d5619a0f3683265f0f6b99e0654b51cfb30f489e17e53de60bb00ed10f2b50c555d819c59f8e6fdee3cd45f316c3ad4288fd71fc44c88aa9777dca91c7c5018b4309fd414c001a3ffff94f41c830c8ca0fce8dcb03b60adca615fcc6f12d9203176602e6cb96a761347018529a054908683295592062248db20c7845df68470381ea6a4d877bb232a181207387cfe6753146345016ced81d7d58d34db2181624db1435681b5f2b0c082551260d1578c98a29e681655cbd42eeb15ba0ff92c0800c2800527fffd7fffa800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7563775232) (instOfNatNat (nat_lit 7563775232))) (@OfNat.ofNat Nat (nat_lit 7564358980) (instOfNatNat (nat_lit 7564358980))) (@OfNat.ofNat Nat (nat_lit 5740596411329520363580908135822604424328693992978842441861240088528048690116379311142661098409823129826131940874437731845386558043127427590543090456074311757633842278350470285507786710387072375088268988142953254823994962876604448899238421489609884068032619753758970879216505591118663887071137653977724062741919711564840408102669999067513130808970377823032039203492791429842810781332882012131528454774081494786284710044724037447953393679850633972898878897818211362890115145007254494970782254555479599624725562883538913287851875222405673491867024046055242331341844278550528960552101075899687916532762146401437829490329163620033432731127164520900879130688989992054863681094618948304510154598362430112695550563435446652049923947083301674256847124298768988298310687982081337217856148157602708881271243024406349138449979934218186854177964524667204004355795139410014593090925741807436287006508013543119836376165572744869801949304283290095058346780230734595704237313743827212436037399562569808747928670312198895153915218390029771557769788430405368734826409697947622696331324184250659379501061339050572884591393105837876745470947888353162357718065980265367799402565325787398729816304841010797585645887843264102590421810024759064607015417404058980130366007056394933003075088766565678196703397837875739193795963275322132290505187034132561679805506579851785469494947801390236409347342142075677885699025033762192585408077229823951638722536540154857497830038941036529898000871812094305147808378999904268015464717467187669253045569563766175466049561030075017145991785953047184198858085120316118884657659145346886016475957710796193641369661986683472454285732702200889935075467425423318966860239476452509421411166864899800677709054415168774541021332838100590274318308301570948256105815286326947529331866108507289697063837899066969674337644868845459713912721493890494608003752727190323563297052429223372925143566921631327446077013109941712384887631436723117298687149853889254813807910001303987107994526272838191849001602566123167246518890874127700766118465262051572483756319422784297261206178272439909820227801449006206486943047716421605270474970952752729844499678299050363655633332806051197710493941974233340168874143813430377442305461789703249453354434092524977079513223775506346898391233463091362879151474734025273511266916245910606463591986245043785611626768219215452804077500878938165078982522554738203034207956872500005851976570549652479948396258900382898985653958516214292825200104107084705350549710062534962327823779699134922974186490703811981385730252150270169898907463345035493626620927246673070141169719121756600756698376689009636730377592229618460985531873301626893740176169869052247821418653384332861221161781764779217725517486003720128699670340462267979243475085636108415404352303592204815554302052132147082015945538895653460479530016149104435483612888619377785372435089725093687998733760981589979597401370319952364591737453044906309230297588204937419437826908869545883397913791428416462814089989112963182988932721311162560773917529534141598352156588443768704483688233301423189364729809565970132943691777377080385328495256649722038293806264119440133225020258178011814294415560122891376744925339492882901869661930787747801845906368399557023096018942362350258945770082665579122344244532375933680425396354573929092174349569865483574424135490422452391931903263482442920064531107091801136067679315322418159385320126842437232428014568116240796880237374681465350446229839513560136887304882630152530910180541138962666936630017937957509771269103448027604340810923430359556563520028246580980277622147999722051234753413121) (instOfNatNat (nat_lit 5740596411329520363580908135822604424328693992978842441861240088528048690116379311142661098409823129826131940874437731845386558043127427590543090456074311757633842278350470285507786710387072375088268988142953254823994962876604448899238421489609884068032619753758970879216505591118663887071137653977724062741919711564840408102669999067513130808970377823032039203492791429842810781332882012131528454774081494786284710044724037447953393679850633972898878897818211362890115145007254494970782254555479599624725562883538913287851875222405673491867024046055242331341844278550528960552101075899687916532762146401437829490329163620033432731127164520900879130688989992054863681094618948304510154598362430112695550563435446652049923947083301674256847124298768988298310687982081337217856148157602708881271243024406349138449979934218186854177964524667204004355795139410014593090925741807436287006508013543119836376165572744869801949304283290095058346780230734595704237313743827212436037399562569808747928670312198895153915218390029771557769788430405368734826409697947622696331324184250659379501061339050572884591393105837876745470947888353162357718065980265367799402565325787398729816304841010797585645887843264102590421810024759064607015417404058980130366007056394933003075088766565678196703397837875739193795963275322132290505187034132561679805506579851785469494947801390236409347342142075677885699025033762192585408077229823951638722536540154857497830038941036529898000871812094305147808378999904268015464717467187669253045569563766175466049561030075017145991785953047184198858085120316118884657659145346886016475957710796193641369661986683472454285732702200889935075467425423318966860239476452509421411166864899800677709054415168774541021332838100590274318308301570948256105815286326947529331866108507289697063837899066969674337644868845459713912721493890494608003752727190323563297052429223372925143566921631327446077013109941712384887631436723117298687149853889254813807910001303987107994526272838191849001602566123167246518890874127700766118465262051572483756319422784297261206178272439909820227801449006206486943047716421605270474970952752729844499678299050363655633332806051197710493941974233340168874143813430377442305461789703249453354434092524977079513223775506346898391233463091362879151474734025273511266916245910606463591986245043785611626768219215452804077500878938165078982522554738203034207956872500005851976570549652479948396258900382898985653958516214292825200104107084705350549710062534962327823779699134922974186490703811981385730252150270169898907463345035493626620927246673070141169719121756600756698376689009636730377592229618460985531873301626893740176169869052247821418653384332861221161781764779217725517486003720128699670340462267979243475085636108415404352303592204815554302052132147082015945538895653460479530016149104435483612888619377785372435089725093687998733760981589979597401370319952364591737453044906309230297588204937419437826908869545883397913791428416462814089989112963182988932721311162560773917529534141598352156588443768704483688233301423189364729809565970132943691777377080385328495256649722038293806264119440133225020258178011814294415560122891376744925339492882901869661930787747801845906368399557023096018942362350258945770082665579122344244532375933680425396354573929092174349569865483574424135490422452391931903263482442920064531107091801136067679315322418159385320126842437232428014568116240796880237374681465350446229839513560136887304882630152530910180541138962666936630017937957509771269103448027604340810923430359556563520028246580980277622147999722051234753413121)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece235_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece235_q852_oai
