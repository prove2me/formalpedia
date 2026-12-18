-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece494_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:22.699774+00:00
-- url     : https://prove2.me/submissions/f89f9175-e82a-4b4e-ab06-0c4ed4da7284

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
private theorem piece494_q852_oai : Chunk 22687648604 22698424048 :=
  certify 0xe76873cf5ca944cdbf03ab04546d0d18e9adf80be524e1e9fd53f582a12c07ffff7fffa800427fffaa63a27f6546d53cb9ee48110a2c065e89ab66dd4c900b0ee2fc5d6d44a238206d04cc3c6c122f6b37140703ab6cb2a936a548b796052f5f0697509c4878cbcb027a6a03794a769e2938a044a115a14af24b1fb57240df79b923ce41194d062816537107be977ab2bd0329d5abecc4f7d3f8f59207619fa3af27467e458c7023d3e09469454b9856180e143f165a7613d2efc0ccd0210bc4a376606a220d6a5a01b286f40bd7a159db54782f7186040d2be5ea264d6fdf040c9676ad404e3653de80a826d82ae954d00604c900f3df821da1ecfa78bbe581864c27d5590983eefc0c1c0bb8210c15a7b15e4807f5205a3ecdaf5b903430f8970a659efffabe581b34fba6832e4183bd03650b8ad500946f1782024fa57d4371dfbb70342212bd988fe1855d6381b999519152112bc0a3f2c0e628a72a53b7569f7e0421d80131ae676b26db240ece1fdaa096ca36e041e13b5a54f9f6cd7fc7039c92d494f9aa5b37a0034bd6e614c9ce8af40fdb6640da7e46e15e81c0c03fd9025a3eedf8976029ad30a5f8feadbbb03291312a26f85123de181c493f351b74349eec0e7f5498416795655e80d46cca458a2889a6fc0ef8b33424aa540477e020302f245fce555ef3d7b82006c74339d285b84c0c3024ff7d5944a453177a040021bfffcc0022bfffccb181795b69bd0ec8c77340c77504509ca693f7a3e481a879868b5ac426366b72c0e9cb647e2d6db599d6e4814208097371e11c456f1c0fb59f518cd911e176065072cbbf487ee26941240cd22352e2216eeaa9e64819213d0fe8b189633d03fc19e884ab718509f811d7e6909b5d0de33c103ef8ab5364a47979fe181c8e14d4ee573666bc103a1c10feca11856a9a66581948512310da027abd02beb64ebd2d08709d2d39a02ebf0279f7290520ef0cb033003912cab4678e1cb09a06c907a44bfc71674bf0238702c874762d36df81c0c0fea4846f84f0d57ae0818caa8c64c58436c530c0c8ef0eeea6bb27c0ce281a3c8227251b2f1c4fc0e11f004cb0200e4920804069282c4e82ffbefc0eb14705be94b255cb8600412bf0ee775abd2d31405b12920eb18afa4f186052c614a4d5cbb8433f00f7d720c87076f0a658a0203029c958008e2eb9e7b618186e366fb802dc61aac50070f6b833b3d20b3e8203fea9c20793a04489c3020011dfffe200125fffe37b53f2a5d70c2d90ad9205ed3c26054d51a9c1c301a30178beb48c91800e3815f694995a9684ba6cc5001902a668cd31dece459206b91b3694da9d30a5c30336d409f894b1daa5f81d458051ee6a554bb94c902789c31c7abb77af716381c9cb6cea5915fe18171c0e0d2a6bb9d6c8810d860555cd673d987746fec303e72febc6bc975cc06181bc7f56ba096ac0da1642fd75760375e081d79100b4b84dc406fc08004c8002c7fff77ffef80002800008000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22687648604) (instOfNatNat (nat_lit 22687648604))) (@OfNat.ofNat Nat (nat_lit 22698424048) (instOfNatNat (nat_lit 22698424048))) (@OfNat.ofNat Nat (nat_lit 174960908241907346420632904940722714446890532658432829452878112187171566710436154550624207362391820544771056912055925899445895418641638733184846189531041272170172337970122153137685021939600194747819106528616904069540386226111943675677146392035150761491793152401398632081988143945924543894038436375562798967367437196352576556902783078165037700942692474142725828321831505628877194494991975440238702200416035199290852498309878054856543511628116883547953084660415185445580817752381625681515568794996546826444044756458148240925763631895840201246556044283557866049572210267733755852619104147368817743781809545423697645696830708286144643403677613973865848579175102646885742753114154307675736889428773189518960747074361303797115342595508992106593002441376820917741874511276456002827836225044184947152883741038179204121667922662818126797394682726600428731905297520386198804544673670043421322977932396587515268880765514768123749746031788513397670749094948812516913369896035705052176520101340047704634707520514219183228713443821566709266471347822305503824546785502962782462255583537618233080157996265259667605076724620152785300050642495893115303356554220455403039519161390160595926877056920911873944120637002245491606299644896290606884092530355688735049098160475789196046070281167899157913612003897815405768893069915440819873534236808108829103063307244597427795807876438876055517312498576190943622483639919207280266814094096694719294936237007957323084785705848087332325705873904569885043335860983239068914357767581400929266412371474387487051495318071488371790534989674834058061192349339024093215711620465934022452245500565298354543830156263219224479267023786725833892204626270960085496356274231186273261541786787637899340196607081601195907500239061954916777115972118897971592854252042400274117140210024532768693357016681914455966033254529858910122459394533145199203255767954175675038483368310687701561718085929233736439255167860957269899873863447165090774561034829944667309158991455207552882450234181329190016307545184962895767068210560787886328764404829404857313919760462732389800163480935276312370344035957919456340626777795555950195097043888937624970359967294836439816749253350635487222880850822557944205580769478856636532462080856222803283855435936405555750736010737871813518813705262910330280896147384090561729591095744625873541084088251658817201612136157847804600314810590377690060961335630122246812972480251090433826582322481607556605991562994580245140231231590506400057574771449472381644709892257657431431728905568880956381754336190444090566836482772523051690274162256249840372239516765288166172655621) (instOfNatNat (nat_lit 174960908241907346420632904940722714446890532658432829452878112187171566710436154550624207362391820544771056912055925899445895418641638733184846189531041272170172337970122153137685021939600194747819106528616904069540386226111943675677146392035150761491793152401398632081988143945924543894038436375562798967367437196352576556902783078165037700942692474142725828321831505628877194494991975440238702200416035199290852498309878054856543511628116883547953084660415185445580817752381625681515568794996546826444044756458148240925763631895840201246556044283557866049572210267733755852619104147368817743781809545423697645696830708286144643403677613973865848579175102646885742753114154307675736889428773189518960747074361303797115342595508992106593002441376820917741874511276456002827836225044184947152883741038179204121667922662818126797394682726600428731905297520386198804544673670043421322977932396587515268880765514768123749746031788513397670749094948812516913369896035705052176520101340047704634707520514219183228713443821566709266471347822305503824546785502962782462255583537618233080157996265259667605076724620152785300050642495893115303356554220455403039519161390160595926877056920911873944120637002245491606299644896290606884092530355688735049098160475789196046070281167899157913612003897815405768893069915440819873534236808108829103063307244597427795807876438876055517312498576190943622483639919207280266814094096694719294936237007957323084785705848087332325705873904569885043335860983239068914357767581400929266412371474387487051495318071488371790534989674834058061192349339024093215711620465934022452245500565298354543830156263219224479267023786725833892204626270960085496356274231186273261541786787637899340196607081601195907500239061954916777115972118897971592854252042400274117140210024532768693357016681914455966033254529858910122459394533145199203255767954175675038483368310687701561718085929233736439255167860957269899873863447165090774561034829944667309158991455207552882450234181329190016307545184962895767068210560787886328764404829404857313919760462732389800163480935276312370344035957919456340626777795555950195097043888937624970359967294836439816749253350635487222880850822557944205580769478856636532462080856222803283855435936405555750736010737871813518813705262910330280896147384090561729591095744625873541084088251658817201612136157847804600314810590377690060961335630122246812972480251090433826582322481607556605991562994580245140231231590506400057574771449472381644709892257657431431728905568880956381754336190444090566836482772523051690274162256249840372239516765288166172655621)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece494_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece494_q852_oai
