-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece111_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:57:06.249479+00:00
-- url     : https://prove2.me/submissions/012c836b-e197-4030-9657-aa8aad562668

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
private theorem piece111_q852_oai : Chunk 3800745972 3801413688 :=
  certify 0x325b07b892fed519aac50267e2c46f79b9593df29204968677838892e9e6514070aab6cf70aaaab88a281050454ff7c240e0c96f2c084c6c9046fd9f6a996a480ac05b46ffa7bfafcc14902394134467e521426bd6678100581004d5378071e7b6e4389122e4d02460870151f3e4509f825813d4ab49c5630f8f744b2c0876539993d4e69ef832481332d6499d7ef91f72b1c08cff5eab546770ee3628137028542fd0d132a1552c09550c9718136046d7e04f51312706629f8b4d32409dcaa551748c0b15e815251c1e0fdb2d6c7d0c0aeea1897fee4e7c0e62810de2fddb7ea66557a3c902294616f857e9a59d803857ca9c72bb23b25c50248b69f12b6a39fe3e92a78100699005070db500f53703dbef86b4d02e53c43e93ebd78ce9f2581319c4e72efd15df2d4b4d028923bedf6e01138d4239a03fdae8973b224bd1d43021a4476029f7b210a1e6581303ec17b3b5b596f3b49025ca1d8f40c5d60b3ac49a047a54c15ad950da9035d3408ab256fb44711750e08123f899771b367dec714902a6a52f52bfa076e96d92048e75d0ee32f565c90b4b01e022970849f5f7fe98a04c8cec7e2eeb22b70952409eafc8d06b3c935e2f8e04dfda1e78e76cdcc3347025b094483882b0a4221811ec3755ac5b14ed850c097f31827af50390cf86046d011348d9a15f1367534091cba527b9cd3c5661e428812640b7163663866258f4d025ee0a12344a0c5768204a8182513187f02cc0e1340fcfcafac8422655c817ba74747bf596ea3451c0956bdd0acadcf384a08128d7bf393bd3ac62bf4902605023bebf638b45f812ecc586eb9e7a904354902648dcdf28ea7d715603a781217bc80e30fcf09bf51c0952b60ffd69333383fa966008f7faf7e8987b35a89ab6f764bd702fc26456789ea604ec866dfaacd7633afa8167fd013da4eb06263813d88bf9de2bb2339028feda99577ebfd2e5a9204a3570fbcdcc77413f023c1528321450b185dd79a04c6914b5b7555ea523524090cadd56879143c59dc69e04cfb6c0afa14498c843024b3786fbf74d128b9772a204e46aaae7e2594664d140ab8e793efa6b2e1ba8604e82daf5debb09653f0245bb743f8996a75661814936dc653a9c515ded1c0a8eb3f9abe25d889d62813724b6057082e180751c097acfa2d9f538018d62814515cdbc1a2707b1b149025da77d396933e97d82051a53797e3d46afba0f4b025aa19b563c93e5f981e581b977cd6eea504833d0251c65b34755c314f6059a04c95832ff7ac9e1f9aad3408035f802bd7ffce7ffca800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3800745972) (instOfNatNat (nat_lit 3800745972))) (@OfNat.ofNat Nat (nat_lit 3801413688) (instOfNatNat (nat_lit 3801413688))) (@OfNat.ofNat Nat (nat_lit 652612204200013696610289189475173818628829795577607775739578262787757607227646258253290406913823727920374490285395597573619446661170522259346772177323838409762822799485254405462229905938078778159589828906698963005288350156055724614041269581196671208825898469326286028153084589445451365269075507081214478368179556231309332681502030848607756655345951347274769892635718024683545526947189139795911532544106793296523237375170386044561843978502882840226509905199946159122869202256742359044392145907531135613158376635756003265006764278066670026557376050326598117692126997601375955131757340271012379948141127954773434157097033950081704375453102925982507872985287443762347125320609045108304019162327379060316105928425788965931247605241108529638854724818376428525098243160573112069834758576479610665595648052880787667990586630727268578242249545164051475370012621901628290592590774919545740140376355276240799766751553136801878205770744855974290607670826755778330957424770991988036079498740271602093448475848405196713511324435159749081940781887709211527326594063530102565071208444093559472938530488391567575950755891012663315367026200416248184654407578409848287726827140469175178098663665740841749654545827371766060052082583195020281758320459296115389141120023912615732121769415239356261966174905622304851454747874479620639454660236603202332661106233312608138369911081189633755650461287182053374147025467557591178311593123411804866693358944342990650479321272950408989832662623458528667072771177631048758684570478707391569076613537512523118706726963116942094928803822491188846524088763886484855617210473244213173900146960105184689429114443964349613152101690111805636628430524399841625126705110332144499606112751092309335993838122475567793375190973130981451147448825128648619321825987966543560694915419673019704169307173394888648865495716528672047163415190201540269921953671860938166301900552250665208504594205717497580521792406788706647747045823858269043256341061451327565076374100630640486097276372388699443062525956776820809593962909146785245285913255049787121651841428574050265983531012085728415886257286152809161444783788544205968395687785859528423026754562731867505743358941361386257842772738113644003577518075931611046367751028999412584651281147618893821649616896) (instOfNatNat (nat_lit 652612204200013696610289189475173818628829795577607775739578262787757607227646258253290406913823727920374490285395597573619446661170522259346772177323838409762822799485254405462229905938078778159589828906698963005288350156055724614041269581196671208825898469326286028153084589445451365269075507081214478368179556231309332681502030848607756655345951347274769892635718024683545526947189139795911532544106793296523237375170386044561843978502882840226509905199946159122869202256742359044392145907531135613158376635756003265006764278066670026557376050326598117692126997601375955131757340271012379948141127954773434157097033950081704375453102925982507872985287443762347125320609045108304019162327379060316105928425788965931247605241108529638854724818376428525098243160573112069834758576479610665595648052880787667990586630727268578242249545164051475370012621901628290592590774919545740140376355276240799766751553136801878205770744855974290607670826755778330957424770991988036079498740271602093448475848405196713511324435159749081940781887709211527326594063530102565071208444093559472938530488391567575950755891012663315367026200416248184654407578409848287726827140469175178098663665740841749654545827371766060052082583195020281758320459296115389141120023912615732121769415239356261966174905622304851454747874479620639454660236603202332661106233312608138369911081189633755650461287182053374147025467557591178311593123411804866693358944342990650479321272950408989832662623458528667072771177631048758684570478707391569076613537512523118706726963116942094928803822491188846524088763886484855617210473244213173900146960105184689429114443964349613152101690111805636628430524399841625126705110332144499606112751092309335993838122475567793375190973130981451147448825128648619321825987966543560694915419673019704169307173394888648865495716528672047163415190201540269921953671860938166301900552250665208504594205717497580521792406788706647747045823858269043256341061451327565076374100630640486097276372388699443062525956776820809593962909146785245285913255049787121651841428574050265983531012085728415886257286152809161444783788544205968395687785859528423026754562731867505743358941361386257842772738113644003577518075931611046367751028999412584651281147618893821649616896)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece111_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece111_q852_oai
