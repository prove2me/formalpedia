-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece176_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:50.827335+00:00
-- url     : https://prove2.me/submissions/65847e3a-1c3f-4d15-a3fb-5315bb9c342a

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
private theorem piece176_q852_oai : Chunk 3818333276 3818640141 :=
  certify 0x158fdd9bbf81ea883d38e04a7adbbbfdd189e3bf00375c7bf5270c6d9d80ddcec6cb59d5c48f531c05ae5051e62d23af3d8604343a35a09f805e6f3140a48b5addfb51bf617e04065299d25dbc4d3b0407fec6bbd3c6ea0cc46a4814b1ad9fe526ab6a9022cd01235e2ed6f9bde41908a01ee01d48db5fe27cbf01fac0374f4ad5a07a170956b840a71efcc70235630a9a4ae8259df8167f5ff83754186d6f0c0234320aec0fefb05498e05e300902ed62d72c271408d5fa756cc69698e4e2480933f9dcf20ba987b7c5034bc902f736900db8118c1e8917af121b1c450327cafcc3669d2972030e89004926559d9dc302cf949711e48ba3df21811fa16e01cf02ef79f1a13c0bec64b64d6d81ce2a0813859e9925627e2a24b1c0c97f24ed5f17de487e03da5db59f18c2c90bc3f340fb30ae9ee6f10adc806b97508fda5638ad671c0fe16766be5b75dd403d8c8f8375ee9d4fecb0211cb837966bdc3c98201c12c11096289381bfc7019b23e5e19fb875b720a63398119ea5f3170c04da6100b113d9389e8193a608a370aa5738dc500514b286ed83fb372063f32c6b0229221aec30165c601221f0f620610860708ae4e9595c300fc1ff84bf3618d9097d02eb800c9cfd354ebdaedbf12e85970e5773bcbbb6480ca169db0ad3bd15fc1006df68e6cc6d04bcd14fa7816c35943d7dc6f6dbb1cabfc1a3ec7d50cab99603d1625e31acb2ecbef99c3e19138d88a36380e75a8587f0ab3300fc00b9c0f15a9df981dd5c0a880ac748173270ae6dba3437ab8917c7be817f8e011188bb7e740b314a76e9e614e207003a6481f664f8776d91523900c9beeff68198bbeec626781798bc3fd7af00cb72161fa8bb40c85533cd96004777a65552c3dd1ed0f2457030f4660ba241c815d7c73ffb9a4ff27e5d8b97774c017a4ce0cabde586e30e89392cbfc7d812c5009bd7586807432208e4a02980807bacbb1846b038ecfe0f8cfc8184f480cdb9a046cfabacdc01ec34df19d7c5257be03a002f9e06fb99c072ae5b63e671401c80e7cb398365fa8770adae067163e2fde200fb6e8960102ddfcc5d39f2c3e78054cc22202e56bb48a5be46bcd491dd3aaf6681f7d43038ed704895fc503fab647e73531e2dd80526425077b81346d37da3f5c09189041db4e3f46dd11ab2f5a1d02927bafd874401da5db38b1b16666be992a80838b17ac1007831cb96ed3550025affffe49fe0a11d85f6dbfae32c084ca83bd3d8daa74bbda9e038b49e3f2eb4ec1fdfb240332f3f26dbc67767604554a4a577a67024a2cd34047f00a12ab2ee2985f8e07e7a7223dcf38fae3d47001ddad9e3d7ecdc12723806f1e62022511e4f870c9020001c8ef9cc5e5c999a5812507fffe65f7a2b901d8f357e139ea4599fba5805b7a730be52b8efc50c080181801218000780004800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3818333276) (instOfNatNat (nat_lit 3818333276))) (@OfNat.ofNat Nat (nat_lit 3818640141) (instOfNatNat (nat_lit 3818640141))) (@OfNat.ofNat Nat (nat_lit 1777021541666890717157298153025053902930223098921421384364617128173546156869664465175244481244002011695487796538568709337028848580082737591978470259661767104800534883720987334365479590873874749005915531622763782922589698888441008233345873633733348790082661152985349545012560905046593011336502244950569496093939511628890433551573060410826274956510665007763971446932249800157725397364081592897535737436207989174033655787726189860818045293262668992748440361485403326900368842618265744462826752826178793752949214775661290084156310756049992606255830302350031943833364780326745148940413424776736976944050517547943230468271621483570977027388620356751854627730526967800045908371189223712232048726488283151048049845822214746822931070262885996879251449994523857358683490288537640612092428680968442825201024865855986600473852900075053123352260249831111096314119518182259662396867529425305062981904060196933909178001069243688508387806513583023303385272044977989639337408618535821586304886745923297777497249770057479406607505422152300626955929367183519578882578050624275079084863937252485032523901947895930041579453720170036934244041153779536005193051376786908441949008219348485603148851998459273927061352212676314704720295202332613815882063160517818143201734230714593874653876765811491723886529666309677015958225925361401298758773301864925580319499285112563075541165108277521474116550412637644662669384787003398487779496295730749763956196222733394353653036596611229135609821358505659290219097022807821608198336079670626674893435143291019537172385978077991023756728932347981801897439854389874636952194308845357556230118373090018871236469914765784468536805604022018526834441670060127935973487367358627929612898042744459125350350647463159848428480591814000817083905676779402401609432114209343821493132510598954847270770381971314331269867627085499225897468865679894351713708644717077734674114195373318823094497455658208619886038855580622855163217970961485598482491026318445361994806510117534751688035775237009205013447691784965304752789582838945467989089609090943805897835066257302686839727157216672315790132000563739061440732913501149100722622427192673733200748556829074672874610301943833123818289595367109067337142258075139861849436543920477727424183347588833295180668722033181589458718680060578859779076517436517613636158992645293885464447824336951896245443281595101936651516860538953775938105625192529417344963886559966205006763939658135526909348622930108233363202837606977782928911248769638228174569472) (instOfNatNat (nat_lit 1777021541666890717157298153025053902930223098921421384364617128173546156869664465175244481244002011695487796538568709337028848580082737591978470259661767104800534883720987334365479590873874749005915531622763782922589698888441008233345873633733348790082661152985349545012560905046593011336502244950569496093939511628890433551573060410826274956510665007763971446932249800157725397364081592897535737436207989174033655787726189860818045293262668992748440361485403326900368842618265744462826752826178793752949214775661290084156310756049992606255830302350031943833364780326745148940413424776736976944050517547943230468271621483570977027388620356751854627730526967800045908371189223712232048726488283151048049845822214746822931070262885996879251449994523857358683490288537640612092428680968442825201024865855986600473852900075053123352260249831111096314119518182259662396867529425305062981904060196933909178001069243688508387806513583023303385272044977989639337408618535821586304886745923297777497249770057479406607505422152300626955929367183519578882578050624275079084863937252485032523901947895930041579453720170036934244041153779536005193051376786908441949008219348485603148851998459273927061352212676314704720295202332613815882063160517818143201734230714593874653876765811491723886529666309677015958225925361401298758773301864925580319499285112563075541165108277521474116550412637644662669384787003398487779496295730749763956196222733394353653036596611229135609821358505659290219097022807821608198336079670626674893435143291019537172385978077991023756728932347981801897439854389874636952194308845357556230118373090018871236469914765784468536805604022018526834441670060127935973487367358627929612898042744459125350350647463159848428480591814000817083905676779402401609432114209343821493132510598954847270770381971314331269867627085499225897468865679894351713708644717077734674114195373318823094497455658208619886038855580622855163217970961485598482491026318445361994806510117534751688035775237009205013447691784965304752789582838945467989089609090943805897835066257302686839727157216672315790132000563739061440732913501149100722622427192673733200748556829074672874610301943833123818289595367109067337142258075139861849436543920477727424183347588833295180668722033181589458718680060578859779076517436517613636158992645293885464447824336951896245443281595101936651516860538953775938105625192529417344963886559966205006763939658135526909348622930108233363202837606977782928911248769638228174569472)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece176_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece176_q852_oai
