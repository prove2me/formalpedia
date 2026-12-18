-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece851_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:54:38.660736+00:00
-- url     : https://prove2.me/submissions/c4bd7359-5b77-4ad6-a146-43f9fc096d30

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
private theorem piece851_q852_oai : Chunk 68276921960 68423513576 :=
  certify 0xbfffdbfffc01a1931945554b40bf7240d8b2067585186ee29e28100022fffee0e4edae98d4d4fe42b1c0800117fff6800127fff5800127fff47fffb7fff5800158000ad4a4d9a7fac90f3d49b96077ff7c091852ecbe38f2403d3e4af855690317604f609a6b6d860d301f140c3aba899293b0e4f1e99607d824cad14e08b7ab4c7020006200026000660002326a2418e0f70ddc3a63807e556aa684a70db98ff4d0170c846733af9780762dde7db5a1915b6d1c0c1a074be81222db72e281f786d1e61054d2249c503d117a1a5c20ed6c9f81000350000f000350000dccbf4282f1cf6fd2a372c0c19a69f1c4246b3de6280b3991164b00adffd6c50254c05a32b3f5dfaab6381a913da6f2190c2b2f0c00ea7a7bf8eb44b8ef8601e9547e7c4eb5ce17c300ef74f45e907448e8563803d039ec4a4c5ea5afc08001a800058001a8000532828e5877a3a773f0f96019a20bba721120356f1403cc31533e01180e20f76680a0c050602830263866b8fcf7f72a0e8a01373298af52d171b7040cd8d7a44b23e22dad38e00185f8dcf87b254fb51402434b9fbce0059a148604000d400024000cc00019edd2c30d665dcb44f0f3401cd97b53d000e9e1be6481862cb8a095d5ac460c501db2f77edf5c1391b8200f63d2cfec0cee2b8f1403ffe32c765277998f38e079598efa59a7d09af4050604000c400014000c40000c822ff7ac6d39fcc3dc703f7abf19e47104643f39201cace7d756d182ce80f4b033f60b4ebd1d1cbad9a3815631aa305e28cd26b0c0340f11b1bb7bba31cb8e016feeef300afd9a7883240befb5319a5a79b2df8603092d1c37113f21e9040800178000080016800006dabb1036f79e45a0f8e07d6b4266f18e6b7007c703708843d2174b45db61802b822b4a648582c605c900ecb5a8b810745ebf82016647f122209a45a1314032d55aaa750cabad7e019b61550e329effe9f140800157ffff800147fffef55befed70a456038d6481fe3b381251b1be896cc90223a840e536ab5181159201655e29c32602fb620ccb00e79bc4cc8511ab7801920147671e9eb930ed9d347037e7b83785bf13b77a01f4fa16cadad77370200051ffff60004dffff346d5970d4f0fa818959200b826f50db9402751c303afd0b86bc82aa77b4f9201aa8ac91fa038c5e8f7b340dd05cc0e2328caa3958e03fad93e50a05d845353240f4c04c2ab11c7b6bd8601a06954390ff3aa6f04021597505bf972c907860773be5961d983b2ef40d0a94f5a0a7d21157e033b5cc66951a80a6f40800137fffb800127fffb310425b49b9ed766f8648026e9e83710e25ac728c90375c11ffde4e770583a92011346df6975f97f6bf03c83e8e92b420ba7498a065a775501a3eb3c95d140800128000b8000e7fff980007800048001380011 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 68276921960) (instOfNatNat (nat_lit 68276921960))) (@OfNat.ofNat Nat (nat_lit 68423513576) (instOfNatNat (nat_lit 68423513576))) (@OfNat.ofNat Nat (nat_lit 709552868907564645484937904035028093990979343167734381886801470455865447435147109851509448181670495880550177822747967758139253793287110970393009551110028995640506926551856497663944792478886416101363208860308895699857421740487980381676684181614002501894864691244179772261120924345874083676319349755681898434477109239688846796971423931314382357572987540886519977885989304009035336947241116203026327263707009918304500845778234195656616392273684836399642533301446970138202137434268361885579849888802930427984632837994610237479929876650691137692221069964093568043597040371603520298821063325300934791484789963089055068487904050913132683234012765511461118674081733428230076373977409033295830468345348716828328647829342315910462427484770833232133455548916434096838498290360795994564383629236217465569868090690788839656451535648017506104779714299669750056427981290730110720960417080260189694774617866843210044563187128289112555057921499676865128496186220429088161912014717310256452425960719530787075618634886995040804737914009252802044954323736747836228105577461181011132292745749771371780219846926328496666726935366917478567082349868050620095012515172410148629977375638436809841121774472607710951944740291445205813994221535797780389374085582153439022827509965474618508075264500730480352769383254268054851835411170064600780973834265322885330914985320752089539299198780264984616676494209619657611716127659659344420505572066408703425647029405273276428323325925364265588224531590807078660828156846684680245755399947414509988123730859467113044607221638501161831851191680426667781502117296586722124650951675129524799418793633468259981591177360002532436666137505012769438060080423253656972529624349751280578689683539252511422759374715867925168285752408448061373408039289904484060955036152797463316054259062126245735031489153274253926459882973728315245056288689648035239616926006771276090656182988247853877746506023541950553309015138092003863956488688824917161723213457362485537308662337743322002440006793465041315672904343919903991033746876341817863613191943256352655171914831287655945318099431959799513333561537735271388837088738670488390125335098447746294808430249268072584762241073430483878412812437106485534826424686822795674822637716810013853383373033597505934743539569049179740825112861097925268615199692029050944977996815933435528987313167645518987754639498393334106072803363266677967485380181444991914566244541166606707610425123974028524616660936467939345) (instOfNatNat (nat_lit 709552868907564645484937904035028093990979343167734381886801470455865447435147109851509448181670495880550177822747967758139253793287110970393009551110028995640506926551856497663944792478886416101363208860308895699857421740487980381676684181614002501894864691244179772261120924345874083676319349755681898434477109239688846796971423931314382357572987540886519977885989304009035336947241116203026327263707009918304500845778234195656616392273684836399642533301446970138202137434268361885579849888802930427984632837994610237479929876650691137692221069964093568043597040371603520298821063325300934791484789963089055068487904050913132683234012765511461118674081733428230076373977409033295830468345348716828328647829342315910462427484770833232133455548916434096838498290360795994564383629236217465569868090690788839656451535648017506104779714299669750056427981290730110720960417080260189694774617866843210044563187128289112555057921499676865128496186220429088161912014717310256452425960719530787075618634886995040804737914009252802044954323736747836228105577461181011132292745749771371780219846926328496666726935366917478567082349868050620095012515172410148629977375638436809841121774472607710951944740291445205813994221535797780389374085582153439022827509965474618508075264500730480352769383254268054851835411170064600780973834265322885330914985320752089539299198780264984616676494209619657611716127659659344420505572066408703425647029405273276428323325925364265588224531590807078660828156846684680245755399947414509988123730859467113044607221638501161831851191680426667781502117296586722124650951675129524799418793633468259981591177360002532436666137505012769438060080423253656972529624349751280578689683539252511422759374715867925168285752408448061373408039289904484060955036152797463316054259062126245735031489153274253926459882973728315245056288689648035239616926006771276090656182988247853877746506023541950553309015138092003863956488688824917161723213457362485537308662337743322002440006793465041315672904343919903991033746876341817863613191943256352655171914831287655945318099431959799513333561537735271388837088738670488390125335098447746294808430249268072584762241073430483878412812437106485534826424686822795674822637716810013853383373033597505934743539569049179740825112861097925268615199692029050944977996815933435528987313167645518987754639498393334106072803363266677967485380181444991914566244541166606707610425123974028524616660936467939345)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece851_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece851_q852_oai
