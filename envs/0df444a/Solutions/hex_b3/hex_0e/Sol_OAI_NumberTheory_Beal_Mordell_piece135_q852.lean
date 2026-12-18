-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece135_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:24.843779+00:00
-- url     : https://prove2.me/submissions/bbcd918e-f27c-4a83-8e85-e99cd2473f7c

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
private theorem piece135_q852_oai : Chunk 3809854764 3810132328 :=
  certify 0x7495af8903ffc974a48920595926e394eea672f40a8885eefdf5659266882680ebd8a9abbf7f284efc0874f5d77908bd049c8a19e04bc60b0dfaf94f19704023065115c7e76945e813abecd014bf6488b30c09db439ec74b04f64b860347a2dddc067a9bef40668a8db66f4d90107860355b09eb3171d2054c3016e2d8cf37e87507b8201f8ffe5cef8809aebf0018d6e8cc94804af7a0400513ffffc5e6a10e676a754e22bcb0265f39d9c2c1b9b7fdd29a04aaa8b6eb3ec5baa1c9b3409bcb32012e576661db296050a3444ab333c02085724087e4b3a343f736f676aa6811811aff0d3decf6c4c2cd024be6bbecde79fd379a29a03dca4ecf099528d05d993409865b31867faf946779960456b0c938cc3ee80f40a49a1ef569c8106d1b8e03c26ad127ba227c434302724d39023d8ab0c5f96581408f9ae83cc40e0d5152c07d0656b637262981094960443da3344e7174c97d4702b0c59cbaf164fada4e380c72b3650ed49f05cd0c08017d9925ceb10a775e48101e130eacce3717b90c097b6037abab6d1a47a8e0609d6b209d17306f2714064eaa14d3a46e676668e054027ffd5e24a76d4572403d73acdbe05b6a2d28603ea08f1ea02f802e40806cf36b7bb8b8e90a28128d618b6c9a61401dac902444322cedeb8bd9968a049817fd362737b9dc9f2403ee0a61c7f0a0fcca8600dc2107eef67a3aa643024cdb5c73708b34549a38163d8371b7c600850ac5034a5806d3b48df46a82052ae3bc193510bd26c3025286f5dc7b33a5e7a049e939833b81fd75a714086e3cd21b279a8738a280e3176320d23e2ce570c091c5d32377b01ceee86049d222c0b887ff58cb140a82fe9cbe16cb6367e04dd72c0b60c9fa65b0408f9c5ad2cd9c8a08cbde9e04574637de9eccaeb5040aa06aacd0bad20f19d6a681257aa242ce47a1bb130cd022a2146b56e3849c27f69a064936fbdf966e84d3f028f3690367c73311b5179a03b3086a09bbe59cb7414b0399616d6c8e904b6ce8a06de1d4b4c8557d5af40ae6780c89f73a40daca48165be5d8fed18c254fc0d94220c436589c1e7f64809550ca1b9e0cd0b903166c675cfdbb252f1a3815eec8df13d8c4b5023b9ae2b8391e2a5a7625812c252f2c7d7d66ee0c52c09b934839174d1ca57ae48125adcd8317ae1e50fc09a0d20bd4d08795202a4811889ce7b7a8661a0bd1c0a861213e3e7d8b11da280d2bfcf503d3dbbe8c587f159025435735ed8016b9d7ee2dba01d713c464ef0c06e525313b1eae216879e3a60485ae51b12c8c533afcdbae6bfa84991caa82057cb0e0fa98c7937022cd73ba6766f55a3cc59a055642754eabf4bc69b1406802ee4a6b3d09e1259b5ea81a64d17facacf22dbd9d4c3bc1b1ccb57b0622a88182c9ccd9a11f7e4ec0d9bf18ca8c57a6d3978e06212e1ee6e961a057040b3d90c14974fc4cd8929605a634343f798dea6d0406d668d99206ce5e05dacaa605b884861d1584c3a801bd800e97ffeb7ffe8800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3809854764) (instOfNatNat (nat_lit 3809854764))) (@OfNat.ofNat Nat (nat_lit 3810132328) (instOfNatNat (nat_lit 3810132328))) (@OfNat.ofNat Nat (nat_lit 106562370350968945772518036641992932069992731494222913128769298162271943833334021807151369051194366279405930064889626891426662090508783942594757942075626183799441315910956168377054332556853117209478214823393221598455704204095578989467300859259782465759050537353426995230318620309965755516751247664119646245634209615480374547318771530073107186840899780621349410154538836762408106613825860153759980670534392547988233743795200243044845429626225332096887224236061568401475858375935920624817300953769465007926302280846036289698235366324326381540858769621588851223481055675549925654410205781173741295248233447718565254492318125828453104086123375475960647875559367548924325820104984318348688636362720888163828610030948782606073467739306219575812436389080407654808945999600342473427638598649575640379322848025980529276948237749405250220171110724362536291056456413426037865988821601684493250903163256007965912117873038215557116085260494682786592801638725444249468460268737802243957468769705448104879123348409883917845946226468700968792321124389700608007192758452347932476383298144075209544903356027360376889844095444313470111401082788927247907253070210521432185390611753075544927008959577960041311188101113267377099897576446709352180257521658911840714162958155260551803449601700981537230009589665245573882192578521407671000355602664212484229904487990587276702330621286127778423561175181558117843810551686046690768608809036303114131722489557635407476810156147480404966075479049040635792642077655712906454929868309608970804300225276176472813678802390048653571412089583235285373272827689779467535043392186821520279668528799259700232755532646601610368443424767903413349949551525618207170644482639090732870185134758142447148674035849643177297095051879105385407414749213613248037491369565549473731154848530241405601863254152983746350941036154574959698470197150221953959609631840737065543253104136324947464973146013549685058814344165655702875094636992576108290390428153826545450390459073116939543250852442815986601941320130328543654125779384564156895087341984510740555407433389306951088203452485488010024920539911113640921247494584799698501737708410631370757525301276570948976590255111188511148636071435671030889363779266556694143234848540756983901935499388737211599934343282991333254265551132878605691934039409094305175953411463474553197803447597520184145406864899917201060133851496960331632591392659690149589597458959494198564563485616184915461076070978839319195856499341103522560201657187649431499714261323642150446515088235375828549583066896649701088975454985541003935220366774788455136010247028221431232300393357030308914830810546176) (instOfNatNat (nat_lit 106562370350968945772518036641992932069992731494222913128769298162271943833334021807151369051194366279405930064889626891426662090508783942594757942075626183799441315910956168377054332556853117209478214823393221598455704204095578989467300859259782465759050537353426995230318620309965755516751247664119646245634209615480374547318771530073107186840899780621349410154538836762408106613825860153759980670534392547988233743795200243044845429626225332096887224236061568401475858375935920624817300953769465007926302280846036289698235366324326381540858769621588851223481055675549925654410205781173741295248233447718565254492318125828453104086123375475960647875559367548924325820104984318348688636362720888163828610030948782606073467739306219575812436389080407654808945999600342473427638598649575640379322848025980529276948237749405250220171110724362536291056456413426037865988821601684493250903163256007965912117873038215557116085260494682786592801638725444249468460268737802243957468769705448104879123348409883917845946226468700968792321124389700608007192758452347932476383298144075209544903356027360376889844095444313470111401082788927247907253070210521432185390611753075544927008959577960041311188101113267377099897576446709352180257521658911840714162958155260551803449601700981537230009589665245573882192578521407671000355602664212484229904487990587276702330621286127778423561175181558117843810551686046690768608809036303114131722489557635407476810156147480404966075479049040635792642077655712906454929868309608970804300225276176472813678802390048653571412089583235285373272827689779467535043392186821520279668528799259700232755532646601610368443424767903413349949551525618207170644482639090732870185134758142447148674035849643177297095051879105385407414749213613248037491369565549473731154848530241405601863254152983746350941036154574959698470197150221953959609631840737065543253104136324947464973146013549685058814344165655702875094636992576108290390428153826545450390459073116939543250852442815986601941320130328543654125779384564156895087341984510740555407433389306951088203452485488010024920539911113640921247494584799698501737708410631370757525301276570948976590255111188511148636071435671030889363779266556694143234848540756983901935499388737211599934343282991333254265551132878605691934039409094305175953411463474553197803447597520184145406864899917201060133851496960331632591392659690149589597458959494198564563485616184915461076070978839319195856499341103522560201657187649431499714261323642150446515088235375828549583066896649701088975454985541003935220366774788455136010247028221431232300393357030308914830810546176)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece135_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece135_q852_oai
