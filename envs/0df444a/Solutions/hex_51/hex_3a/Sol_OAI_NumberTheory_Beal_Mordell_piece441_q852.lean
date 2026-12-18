-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece441_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:32.639383+00:00
-- url     : https://prove2.me/submissions/137a4c28-6aea-4269-9e10-25365e0dacfd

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
private theorem piece441_q852_oai : Chunk 18804738836 18812253036 :=
  certify 0xf7ec1529abf980c33f007ac160102de9dea79467bab80616231991854ccbddcf12e653af9214862e480574f163d111862520ac73c039386a026ea125a787bdbf730edb6e886d136b4c0e6e489721e0a5db400073fffff867cb764666458ef8b240f93c4c50899c12106e6481b10824e881f7a7860c5023a0dd89b6e0f7859063813bff50157a96fdc6b51c0935559f6d897d2d2f68e07eeb02f036795aed4c30353490a2abf80a31a8201fddfb825e0fa713b037ebd985bc7189fa06565817dc7a9fbf5f2ed38d0c0d7ae25da90cf5d71e804743c794b0786f7ec5bf855c05c48211cc74e7c5c7fe523cc5b9a5e4a5101f2c03f872ba055907206f95816a8086758cb455a40b4ebb3c61eb1d229c6d9daa581f09dd370d963c3fb8450047459384e7af4bbc5c4ca206d8e2b45e3e44c37d5aad4346cd5cb70f439606725c876e136379f3f009fa70460bc348533b99ff2b207d1d212efa85ae33af8a21c2ef7494608f64051a200e4d3dace8b32edc5c79de2b61bafa3318a06a8fb45a9eb600139ffffe00139ffffffefb6f1be770eef5e181b832a07152ae5fb901080cf19cb76ab78f36381cbf7f446714f8335fc5034d62a6cafff9b2be82060c2a113bd7d61cebf037be809fd02ef3f69f81a3d2b3cc6f92b3b3ff1c0dd65e8c3c7fef606a860131ba3a0903a4583ec565d30366d975c679bb61e6caf78c128e2dc7e1f470321ccc34f6f0a7e8067f6a32844b43cbe10843200f5a09c7344f29ad6389250e580529118a2aa0b8cb78004f7ffff15427e650bf95446fda480254354c95dc772c9d4502a271856f8ea2eab1e181df086a5895433d51c04900641ee6b0235d63fec692077c5567e85ee004e40322e79ace276540e68607d2afa65ea8196ce40098be570a85ecebf1860231b8939f164675374303f4ee56752a2263a1a18198c55e0f96e9b6c5d0c0d4734eda899c9062a081199d04b7a029564541030ed3803230f906d5f81b67dff4d33362fb3d02baaa2e2206c1726df8166bbaeeb725b7716151c01c75cee8dd9dce34e86024714f16e2f1423fbd30b5302d1f4adf4bf9c997d85d77d0caadacdbfac5030889c352291c50a28205e1526830ee664e520524019831b47b2ff5f3756296aa8012b299d65b28efe1c428b2d73f7fbf28a065948b3154285ed4f40d26d441313901778fa9e9f9182312749975897c7a98b0fc215d5b79cb511a62a2079e761e3689db32dd8249ba8e47e81879f807f8977650223df8bd030dfff5e6545ec1fc6376babed8fbc5cf00ad6a803743a4ce270bd083533e81111fa206f7a2acc6efecb2ef74bc803426984e9c869202df6be33a2190e64f40e89c102ed363a6d0286067115bf1d144c0c092c0a0d7b56007c5fd8116d52cd8d2d8212c1569bd7dc9018d7bdb5c093186568d9fd365e8888a680c61e1bced234b0381c18d5f581b88320d99a490ac30babfdfed30db247ea481aeb3da601bf4bbb8004f7ffffe4b6edadfc6563ff67e9606cf2e3989c63df2166b24050048a9b10d8ba176026a3a60377ae1b051857ac96402458ac541dd8c2dc7eee5ad377639bacc080050800037fffe7fff7800017ffff8000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 18804738836) (instOfNatNat (nat_lit 18804738836))) (@OfNat.ofNat Nat (nat_lit 18812253036) (instOfNatNat (nat_lit 18812253036))) (@OfNat.ofNat Nat (nat_lit 2763348398142765895910865300245578033487956110456348305067425041117060071006392160248028781724151370894559951293294671818414146677632254129060749055932756884981816375841333829857001691821504230885689060624845513206500014722448089273652805217655352519509428673533115680768435376119047736926013926628516351856261601492367095019771357707612290509539636598056099668828322332623808685215244143702646784627277765085718376459691201730144365127438386730763272660032175313813830611852014163454040634342482690168268674967793507593393000974188105318037202505166564429279388120128022530368362685992218871247214730221950813531064621212196625506623571359956347351358759987255817986115921423535312922149730235335764773031801525398542982946950773645036307695027721945882362739915904672673513020345050506381336524360223532830328064595059343677049533511559878220131660718996924534747103001100423904430006175946339616175831577185863057538952096743908998853280810522324009264243797282921025433051819364862066363911203242953607007114911172542487456889492339852905576597259928824125073286549150760063001210033027705396625343616596678358775720791388683058932312456891100612282961895696128832872411588202239330472461970719760515197742766238465664549727612785755374264016236234398505704465622634230712007270142926808358924285844701190875567219693330818769783042420207652317125437929670783962308377808103004442190924369671708279129636745242042294945638881865115479128606277042182501114536854491377193682778968636833677098152976772506645324330195173763570550836084743795988453942534271892361754689828039083562953368188449755963726817383836351586090460657086097747396628986718933762697770058921627547545874030997171906038523085799474896892762564769368433798000281123924601720183079624653054991409943052671010146309190766510075032208714466167712660069310127795356082400715465887705242503999059697571355929440510830147706900349294243035696814213503735880642769653066245948886432098540090805626220841806272012496417273367669037549334271654120588603344439670822885368537669878445525507424868775647987108692303124944266320027387620221186863022307136591208174179566099958182986457020182639736657552580332577266775591159194571779641797983921395995484712930459285739449082346378765978954604977871058101447545432172547092014509238919258847170895779578513027628126253968275884369730287449389678516681736063128774581316845122371085988862587855032314811567200126102483864033693904913779065714293061963651136059817179624520082096518262982744952945006326247299698821547349489224566360461341300533601515409474392044337777666988275094074994960261685889315427076539406347438386202429504667487746443947645779442445036775472752124994841287467642758629304995857871005083603530351068089164549547509460173498875908) (instOfNatNat (nat_lit 2763348398142765895910865300245578033487956110456348305067425041117060071006392160248028781724151370894559951293294671818414146677632254129060749055932756884981816375841333829857001691821504230885689060624845513206500014722448089273652805217655352519509428673533115680768435376119047736926013926628516351856261601492367095019771357707612290509539636598056099668828322332623808685215244143702646784627277765085718376459691201730144365127438386730763272660032175313813830611852014163454040634342482690168268674967793507593393000974188105318037202505166564429279388120128022530368362685992218871247214730221950813531064621212196625506623571359956347351358759987255817986115921423535312922149730235335764773031801525398542982946950773645036307695027721945882362739915904672673513020345050506381336524360223532830328064595059343677049533511559878220131660718996924534747103001100423904430006175946339616175831577185863057538952096743908998853280810522324009264243797282921025433051819364862066363911203242953607007114911172542487456889492339852905576597259928824125073286549150760063001210033027705396625343616596678358775720791388683058932312456891100612282961895696128832872411588202239330472461970719760515197742766238465664549727612785755374264016236234398505704465622634230712007270142926808358924285844701190875567219693330818769783042420207652317125437929670783962308377808103004442190924369671708279129636745242042294945638881865115479128606277042182501114536854491377193682778968636833677098152976772506645324330195173763570550836084743795988453942534271892361754689828039083562953368188449755963726817383836351586090460657086097747396628986718933762697770058921627547545874030997171906038523085799474896892762564769368433798000281123924601720183079624653054991409943052671010146309190766510075032208714466167712660069310127795356082400715465887705242503999059697571355929440510830147706900349294243035696814213503735880642769653066245948886432098540090805626220841806272012496417273367669037549334271654120588603344439670822885368537669878445525507424868775647987108692303124944266320027387620221186863022307136591208174179566099958182986457020182639736657552580332577266775591159194571779641797983921395995484712930459285739449082346378765978954604977871058101447545432172547092014509238919258847170895779578513027628126253968275884369730287449389678516681736063128774581316845122371085988862587855032314811567200126102483864033693904913779065714293061963651136059817179624520082096518262982744952945006326247299698821547349489224566360461341300533601515409474392044337777666988275094074994960261685889315427076539406347438386202429504667487746443947645779442445036775472752124994841287467642758629304995857871005083603530351068089164549547509460173498875908)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece441_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece441_q852_oai
