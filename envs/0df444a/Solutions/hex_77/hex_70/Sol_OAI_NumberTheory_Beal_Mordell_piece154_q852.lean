-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece154_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:49.199794+00:00
-- url     : https://prove2.me/submissions/6f785b13-773b-4896-9742-8580b855cbdc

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
private theorem piece154_q852_oai : Chunk 3814352712 3814647880 :=
  certify 0x3c1daba65c5c25f5cd0c0adcfec52ed44335ea0814f7f2572d91a1d89a903a959fad18b4f5d36fb70e0027b58a070f97ae7fb46f30d5175502bdf78e75bf083671ed4a8ab12d16a0f1f807754763ffab89b60a6ee5d0d32ebc85523b56affc6a54b032e2a1adcd49a57db62803b848f7d3454bd0a90cbb8ae780747a52af54c0614e95c45264d240d3289780624d7669268b86ca0f6e16b5cb02b46880bcbd0033af618168c9bbc0cbc77dbd6f89ec6dd9d8c725915a96dfd3dbf2276ad20e3e794eb6e0102140f540d57bd79cde1cb61c7f51235b29c1ab4077b2da0d5886ebb2dca279df44ce8d0b3be24c0bfb8be555c805101e6f6f694ed5ad96d5b9be330b70d55ceffd4dad571edc992ac782f0aec5eaf53f4de0283f44b0220a0f4ec7536027a4bc5c3892c809d952c0f0c25325c5e8c838a0815bf280fd83fcbc6413726d59e918c9ab5cd216e36db75758c8b3e4ab540c13d9392bccd6c0b4540c1e97d7dc9c7f5403186516e8c0e94f74dcca49d4d98eacc336152ad85382e175cd713b514b016eecfb7f282e61b582893b7afac528b5c54ba0ac8fe45170b315b748b824ed6a9a98d899ab49037c1863f772517c000c3ffffc7e0a506a9b391a87c01340765e49d8c7f172998dfe6812818abb0bfc85f2a73f4d0198b7c6b6b98a9747eb258155780b0c5efd3a89f8f2c083d569f4bbc19f89a5f960549ba44ab5d282fb489cb02202ab45424f2281dae380ea9891e2a41653e52ab2c0a11ef2f66f295ac2818e03fca1161552f434dadfcb011fcfae0ba47ea383d63808b709af6dd56e8706b1c0d6cbb306f841447ae6280a903d4e06b17e7f5f450233d60b7ff91d625661809b04da1c37bb2add111c0b1908dfef5f49aa5e0819cd80596ec1ce563b0c07c41c32b3338df57603335d3d14f6efc29b31406cfcdcc1966ab65fce281b37aef38d3c59d92f0c09b686e0de0542a2148602d6b33dabde5a054a43017505bdf727fa91548203424d03a991f5de69c3024a7501a79d85abb761803e19c42a2db5acecfc06c56017ddb4fc153738a68140b2d3a6e644ff7fc10314dcf2c1287c35a64e3810ce418c5c3ac9be330c08f6347f77cf2563ea6a4806f97948050b8f4d3dcb2c0e5725c95361853dc811f61eaa4ca742ccb2b6cd030adab1d7ba9b133cffa58152e0b2e318aafcbafc08bc2e148d3d6629da41960618f3353f7091ec4f40afc8dad608e67c1c378e065b284275f01920f69f240cfb570086790a2e5da28187ca2b842ce93102856c012d94d4ed4b7b92012fc2d446b0e0f0bb038567a64846c74134b8a03a4bd6a8ee0d7c1afa524000f484b9c0b9d56e04ddef5efbf9c6fc97b47035e3d5546626a585a78a05a1d70826b69d36e40dc688ae3774d6f6e0594ff866296f992e40d7932b2f9cd996beb8600e898c0d80e723a3bf02166dac5a922fc366da16780f375eeb74c075e5b70c066113a07e76521d8181351ec815e362dfa507c2038f3fb1c3938f2dec7fc95a5814ac0339fca88fbb9c1018b5fe1869e96ed98a8f50fb205e031fad786aead3e9922bc2293a50faf5d3960415119e340f71452bf015070eb25eefc6affe8a03e604480c4e6fb23bf0160bdaa9b2fb87526a599a04b3a8e1cea0ce6b6e9d25b1fd0783ac99d809205ec3acedf4840a69bf00d2f0e2ca70f5c98ce1802662c4c6684283501833c15da185f629e47d9baa03db161b262452b2e5ce090d3fe142ba1198a050890aaba048f9ecf405f7ed5c550f1541fbdc7ba6016aba847b307ec37801858004d7fffa7fff7800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3814352712) (instOfNatNat (nat_lit 3814352712))) (@OfNat.ofNat Nat (nat_lit 3814647880) (instOfNatNat (nat_lit 3814647880))) (@OfNat.ofNat Nat (nat_lit 10493117997485839330817200389231054156764195798672984161482090677332429662585337924220673900432969580393613628703535398633528293186291819857843200173106757181824187518640802921027917994701406088054112185286545672168801256172886924217572595318447990070223822569445235574284179202008257123814401217986392897590219348426418712202172110780219722635118184542739654820837990334579788873446182421200582955199022691247246400001529215559866667426069014878988989718881561612020611931964763363313902770184582651669602934480127628126494807540263110027783332818246979290158955388377181969320313390592548063519240658606184902658473516268715079893650133073256452654740687528874061723736088417967502641528031407079480768762159344496128097845180245975441750788133565529656233548794276554932480718602526017419383706951272714494613929025677810702781482897274696988239627877019031709150906788043818512325659518306625807338124095222611176388574849197313811647898421334670178052288975069354515275544557627574245259418692909591854271796968743462082801790559278403340773296294458945242121447453350270104607210880658246590610310061246055885886342552977767025809853507524056726776154287419243210475101182943204068729734868383382110460766815079556331473339893765750445130137508776876924848573854329981788443614188181875020420765069623909376769241309961064206053132484170120463653374265191117736005881338841479333081176828509642361627504051687512613091664175092098283869208695850931945339376524634140403441410049688169783017958577815943901796940213578046681294859737017573471704043347424210330660767097300367827569136348329751183778873940536038486478011359262198820689001917199065789643332293842823851322416777560770113856877911015416037050178317887970219352557550132487918068817682363657317292332872471896967053580862109369001388198543317241318780740139007826802868440242806108658121728636968806934482396348676188031702262094766881118704948810120061148981001472676032047815622403352420757128188102951718616561502651609922457836384466065870147883704334427110409730556534276111006485144905969389375397420809210303055832525482138978047382344783622537293036247847718453091687412251812702349794382475670969414197287102603664515107399659718066266483291778817451077331311686233924552419677341863858273100143457373786826312270706556100085700470799080449673003977849404035299670169998953502659112242302894994886985744962392620527318904475381730468847352660714175038770872749235660052435404573895984060810260680341024502953313416236092568378125503147450511743264236478164591208116681464847662026198958753066516202432547968324342471276350677835831072699173247647999798629265350998931031687585000200949836394356080134112279533244100625126795734508437592472491583339305407330524359255697111726148801124683802689268650799934420988524445726862012841542553191718941424320204457101863318379688563959338001589955327015045081678204911929328835259253705109014349696648193103446416564207117338326331269865282020148788257458033659320265113515043328319543396224554570565019273937366008297909877626271082536581101488691329241322869111913472194686819642654176313344) (instOfNatNat (nat_lit 10493117997485839330817200389231054156764195798672984161482090677332429662585337924220673900432969580393613628703535398633528293186291819857843200173106757181824187518640802921027917994701406088054112185286545672168801256172886924217572595318447990070223822569445235574284179202008257123814401217986392897590219348426418712202172110780219722635118184542739654820837990334579788873446182421200582955199022691247246400001529215559866667426069014878988989718881561612020611931964763363313902770184582651669602934480127628126494807540263110027783332818246979290158955388377181969320313390592548063519240658606184902658473516268715079893650133073256452654740687528874061723736088417967502641528031407079480768762159344496128097845180245975441750788133565529656233548794276554932480718602526017419383706951272714494613929025677810702781482897274696988239627877019031709150906788043818512325659518306625807338124095222611176388574849197313811647898421334670178052288975069354515275544557627574245259418692909591854271796968743462082801790559278403340773296294458945242121447453350270104607210880658246590610310061246055885886342552977767025809853507524056726776154287419243210475101182943204068729734868383382110460766815079556331473339893765750445130137508776876924848573854329981788443614188181875020420765069623909376769241309961064206053132484170120463653374265191117736005881338841479333081176828509642361627504051687512613091664175092098283869208695850931945339376524634140403441410049688169783017958577815943901796940213578046681294859737017573471704043347424210330660767097300367827569136348329751183778873940536038486478011359262198820689001917199065789643332293842823851322416777560770113856877911015416037050178317887970219352557550132487918068817682363657317292332872471896967053580862109369001388198543317241318780740139007826802868440242806108658121728636968806934482396348676188031702262094766881118704948810120061148981001472676032047815622403352420757128188102951718616561502651609922457836384466065870147883704334427110409730556534276111006485144905969389375397420809210303055832525482138978047382344783622537293036247847718453091687412251812702349794382475670969414197287102603664515107399659718066266483291778817451077331311686233924552419677341863858273100143457373786826312270706556100085700470799080449673003977849404035299670169998953502659112242302894994886985744962392620527318904475381730468847352660714175038770872749235660052435404573895984060810260680341024502953313416236092568378125503147450511743264236478164591208116681464847662026198958753066516202432547968324342471276350677835831072699173247647999798629265350998931031687585000200949836394356080134112279533244100625126795734508437592472491583339305407330524359255697111726148801124683802689268650799934420988524445726862012841542553191718941424320204457101863318379688563959338001589955327015045081678204911929328835259253705109014349696648193103446416564207117338326331269865282020148788257458033659320265113515043328319543396224554570565019273937366008297909877626271082536581101488691329241322869111913472194686819642654176313344)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece154_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece154_q852_oai
