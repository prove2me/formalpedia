-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece667_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:33.138082+00:00
-- url     : https://prove2.me/submissions/c13b14e4-bfc0-40d3-b68b-2ae823b0ba52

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
private theorem piece667_q852_oai : Chunk 37983900000 38014055940 :=
  certify 0x1995389652ecc65b5e81a41113172cb5acc021cce82493da3cdadfe481a41113172cb5acbc800087ffff800267fffe250f4df414cd571a6081cb180d5f1c05cc65431c015454187090352fb065960501ab054661f5719a6f24011b115b3624d7952ba28195c6e6d9207fe92de11c03a5288264059e62bcde481320164c64c488cc0fc9946b7b21b67a47e01b8e3bdba7b63e0bb0310e7f0415fa28146e1818201f48e9b3d5debc10360774b05e810f5184229a062b9387d830a53300dc60bc07ca97941e1ef9a01bf8e7892514788fe56d340f632e2f3bd73b1a2372481b769ea8a1b5de824fc0a3742c47e6ba4f5c7e0620c548b41dbead40c25194d8aba41da3262819bc0072882d3ad0ec085f888fdacafc86e0161e14d0d2856196832334085f888fdacafc86deffa0886a9e8841316944b027bc0596363b0492a8201e196ae74b0bb2ec26324031a135dc9e1c4505e80624ffa4f8de6328347bcd00f5e5eb85f17d8db739efa06c150d44e26c71c0113076722f2ab581e810004affffb00048ffff80548c6411381f65ff9f2c05d3817f566b32a9de081b4588630204f77ccc10056e00ef427bf3c17a044ff0734aa3ef6d27040c258638b53f6f79760818632a816789d55daf16cd00b159243fd31b6206d2631c652558ce9adc70336ffe63de973598100048ffff700046ffff59bc733dad563b20f7eccd0246ec65c8e462a0b718a016c3007ccbf2b4e253c700cf993c5a40ad86edc6381cffcf14590c2233e50c0fcc31f9c0e485bf3adba681aca656ffa0a65310e7c9011163152968383be9fe3803e679f2c0b17efe3d020008dfffea0008dfffe7a511698ebec734346181d561b52d334a2d1db732c08035331762caa7d760819875b3e15b8025ebd71c02effdef7a4eddf4818606467bd0777aebfcebf03ae146aed17e1045d815ee5580b440c7b4ab0c0df9e1c934a555c5e6081a8676fd3099df084b0c01f6edd7770daff1b736481def7ff0f88923daddb9cd0335d3985070d798c00019a006bff7a70d097830bf03c1e9e5a4a1bc7eda5de580fd9185272b3ed7abdbc9039c891ce0a1e505471be5800dd714ca045e809fc100abe5cbe0514a2625b239a040011bfffc40011bfffb8aa383db6aa53c5a384cb038bf76152e6d9add1db9207b73fbe31890563a72470017ba5a086f339114e181282df7f546d812e470c0ed8260bd8c43c59d7e0203023220ba5a8042fff76180a7607cb47c84bdabf0c0800247fff6800017fff580004800028000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 37983900000) (instOfNatNat (nat_lit 37983900000))) (@OfNat.ofNat Nat (nat_lit 38014055940) (instOfNatNat (nat_lit 38014055940))) (@OfNat.ofNat Nat (nat_lit 3461608736964738153240023144545353913624043444546764747750456364234243527514445999663544575793717991375218157670770155289306046383721835436522697498257313498252410966614581137182045021490421486100903569848405470670987103389995232879675703075608799278337532676953561924616702621022547839755448919189409506778709566930970517938385942881289316089240297273921792893427609458339822120876615224775214705302506555551615216170693865466390457929192929898044065685333710154015710526138343913857729815905898448690792695018229180412333893311295964285508889977698715679659650748414767201403079802684365129245223509260539655732415460180280639187401269186037526270404904851567953095044635591348471167697051842887463669606956453534060049166127127803070242132356865049324292812275181789266295437909714080659133418691563571510069264550394239350098078704946463406247929070673624933715573680673047020512684670864227630999278810841337150470575289664297723294591509253156235983129944589542813130707208209821661267994963504468412134564010261871697818833938303317447732324542419715645215608749095878073050722793346703624777275086836126885175465287544690486104671887814760165156472531344200709149059358472438256280893186415661903641698837158436716134017108505650098401897849373044907646619172059823078550497053925447206376015395030752758215390523992120652514573115219645595578494653160416494858714375268697656333103409173005463809975295656262735963639952005600275546624566266037427979994342039539139764947206078605429411845899813532360281005772543832197755898524948226815657061215602504002374258427300433465655325077796061225059133375264795851561081783514007576522972784056517448997500392970638675735894686068205634016949334307411406860873681428947762223217877899740468325851306258272689756986127612497780275994595653948387540848321379451159689946000217891492386492534379053177553675903515458974689174406281568286566022177933850906176769470756412130991648030001130405200878071077065658601569904421610871396157115828661054037056825077976461838240727584286920899378962751482415206243178580287842712077516090223363290732334768691259125943662121088666634618718863650588275145076680389875525364114141868695656910261221986791614578697) (instOfNatNat (nat_lit 3461608736964738153240023144545353913624043444546764747750456364234243527514445999663544575793717991375218157670770155289306046383721835436522697498257313498252410966614581137182045021490421486100903569848405470670987103389995232879675703075608799278337532676953561924616702621022547839755448919189409506778709566930970517938385942881289316089240297273921792893427609458339822120876615224775214705302506555551615216170693865466390457929192929898044065685333710154015710526138343913857729815905898448690792695018229180412333893311295964285508889977698715679659650748414767201403079802684365129245223509260539655732415460180280639187401269186037526270404904851567953095044635591348471167697051842887463669606956453534060049166127127803070242132356865049324292812275181789266295437909714080659133418691563571510069264550394239350098078704946463406247929070673624933715573680673047020512684670864227630999278810841337150470575289664297723294591509253156235983129944589542813130707208209821661267994963504468412134564010261871697818833938303317447732324542419715645215608749095878073050722793346703624777275086836126885175465287544690486104671887814760165156472531344200709149059358472438256280893186415661903641698837158436716134017108505650098401897849373044907646619172059823078550497053925447206376015395030752758215390523992120652514573115219645595578494653160416494858714375268697656333103409173005463809975295656262735963639952005600275546624566266037427979994342039539139764947206078605429411845899813532360281005772543832197755898524948226815657061215602504002374258427300433465655325077796061225059133375264795851561081783514007576522972784056517448997500392970638675735894686068205634016949334307411406860873681428947762223217877899740468325851306258272689756986127612497780275994595653948387540848321379451159689946000217891492386492534379053177553675903515458974689174406281568286566022177933850906176769470756412130991648030001130405200878071077065658601569904421610871396157115828661054037056825077976461838240727584286920899378962751482415206243178580287842712077516090223363290732334768691259125943662121088666634618718863650588275145076680389875525364114141868695656910261221986791614578697)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece667_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece667_q852_oai
