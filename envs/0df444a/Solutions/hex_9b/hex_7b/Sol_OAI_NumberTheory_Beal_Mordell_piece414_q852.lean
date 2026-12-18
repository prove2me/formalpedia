-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece414_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:39.401256+00:00
-- url     : https://prove2.me/submissions/9e1226d5-8934-41a5-83ec-5bddcf718d75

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
private theorem piece414_q852_oai : Chunk 15360802372 15364350312 :=
  certify 0x70becdb633e906f5b82021ff1136c7d6107722a06696406a0581beaa57ae1c7e4755cee2b96923f87f1c0f834dda7b7145b95e7560ef32689a6fc0444d14d3d80c0a750c3f602c809d9cca79203b44dbc3f48a436518596d496281d273c69d769ae254b506fde5f173d171a6807de28aab416b682584500c6f1de5737f4d24bbc209db200170044944482c3d4028963b070fc0954966681b9b61112a69accf2a7cee4704ee9102a3aa780383d4e0dedb5da355b1c0172ec394a67dae6b921406ae06b26a7a196a0882e3c35719192019bb43d98cc9e063c547d051aeaedc9f82dd3edc047c4738a01514eb174a2a35d97582b74b672df58c678024cfcb30ed81b6f9e31c00402289b3b128f847e06aff3c4bbd32e8b700d03ad4cd2b36ba1748dda201651439328b9e6d373ce4da66398949248cbf9e062317e8a26cdaec4a3281951b26a899e21807fa5230a0ba8a4e92ac85474dfc197a07b3de4539e8e7f847f3a3d2a36277389a072b6fe5d5a1e10f6d264b03d91032ec01a3f1b1f807b12c81c63884ed37e3bdbd9037de392e9a1162871d1ff2ee9043803445bec5340d27aa12e49e05d78dfdf7f99010401bb00534d4f9891354c0c00b9f250c4100010ffffb000baffff63135d85bc8351766e1d2c0b2c8d9018a661f4218d9603580db1551099c4fd00cb02856b334ea235f61f2e38073427fb22b246db0751c07b90d81debb8c9c48f8e06ca473c6b050932a991401994b25ff49a17dc62281e36c1be1f9cf13503832aed05748c15f38207d7490b2cfcc34e63f02d6e77517001c6c4e8201c4a730c7482ba094dacb02470042d647919099f80faec051e39347833d035e00c78ed59a8f8d063806b72e81cffa389b900a6b6b1b7067c683079765aa061f81d9e12df674e3d85a4ad355de4730283e481773786116deeff5efc0c86c92ee8efb6a5fa0807ae58e2a64dc24496d3554c0d2965b8bef2c5dc6bd157c4a3a9dc984087cf01cd214f99f1428590a18094d0d9d18c8871a2bbf2c008cc5b9334ea9869ee8ae99c851e9d3bd013887e006d5e0e7fdef2666b81f1ed5efb9e940cba1e01d177900dca211f4f9e008b60534931880bb3040cd3e0a397af2d06446414fec2459feea989224ebbab99aad185d883dd8109640388613b202b92851649c153b6f362f12c1d967729b5ac251bc59d0e709613b1d8794b269a7965f8cdabe18a01bd00c202a8a2d8005c7fffa8005b80033800007fffb80003800018000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15360802372) (instOfNatNat (nat_lit 15360802372))) (@OfNat.ofNat Nat (nat_lit 15364350312) (instOfNatNat (nat_lit 15364350312))) (@OfNat.ofNat Nat (nat_lit 2938105112945810114103329741836760044832014488668055511451083479996596429479443783218817179501545912875149580670166811115503483988157533459042998508783449274602419535333528870996216889752472423737624491594181283432358630161295835769101324602859200838730471414952520228341139766688415855531499828717235787604126531679385339199543510198318005407486447090367163526770374961773999114909365463827657951178409973441351220437539916810298558532724112898892731247819324288239223885215929583819849064236973362915062741916857766158264114771472315836201598600371811833551128134071787910241784559440649754006522756756351596728002492462881533716788453434640843976405784432997616266235695208295839990443839239925871092589443934150207399914665814684582357545923651080460405206090913183086480555596360052125211480726376631819397403785096819235627255522092195205215229612803482696193907367579992807412264419053329322064355790194638667573491378897080385981493347265237374378204306258131372861854826990786887403687494782558352211860005716328695626792796336127268125897528085129101158260594374682101587285075407241664888410360335303854175829128009529275072526422753638041692930387425980979502554491092262112197183682678461177285770748943698904927509726974868815936071812006019295203493138030796155020479808441928794868807531672905476939631961786344879091918312824345025458246545009611367103208305346370087247446517997007679402061303349028627135788047005926473330287685530712649583031741947925717768001598107854410920189348114263484621403902212409684345855464195035863729654653670671962352560215566272802900245041652787725469172216188731563433684801141645528605309953906301526639999621103708959857732297120718958921318865309466062928034787418505963668425759325811217378556852570315245617072204641773993888032948187926957768412425170630494700206416499107985883720575168024963520813419228064947546455319321826562347178056450413276865896083694719633128019303191137874123125944920028026735470859742544500756246013002317367993357402479167365817666623430258535587638923216507870726336711062240610251134680471042395088219642773608333740121562645477683341539427520707055963412760512368570895038939139) (instOfNatNat (nat_lit 2938105112945810114103329741836760044832014488668055511451083479996596429479443783218817179501545912875149580670166811115503483988157533459042998508783449274602419535333528870996216889752472423737624491594181283432358630161295835769101324602859200838730471414952520228341139766688415855531499828717235787604126531679385339199543510198318005407486447090367163526770374961773999114909365463827657951178409973441351220437539916810298558532724112898892731247819324288239223885215929583819849064236973362915062741916857766158264114771472315836201598600371811833551128134071787910241784559440649754006522756756351596728002492462881533716788453434640843976405784432997616266235695208295839990443839239925871092589443934150207399914665814684582357545923651080460405206090913183086480555596360052125211480726376631819397403785096819235627255522092195205215229612803482696193907367579992807412264419053329322064355790194638667573491378897080385981493347265237374378204306258131372861854826990786887403687494782558352211860005716328695626792796336127268125897528085129101158260594374682101587285075407241664888410360335303854175829128009529275072526422753638041692930387425980979502554491092262112197183682678461177285770748943698904927509726974868815936071812006019295203493138030796155020479808441928794868807531672905476939631961786344879091918312824345025458246545009611367103208305346370087247446517997007679402061303349028627135788047005926473330287685530712649583031741947925717768001598107854410920189348114263484621403902212409684345855464195035863729654653670671962352560215566272802900245041652787725469172216188731563433684801141645528605309953906301526639999621103708959857732297120718958921318865309466062928034787418505963668425759325811217378556852570315245617072204641773993888032948187926957768412425170630494700206416499107985883720575168024963520813419228064947546455319321826562347178056450413276865896083694719633128019303191137874123125944920028026735470859742544500756246013002317367993357402479167365817666623430258535587638923216507870726336711062240610251134680471042395088219642773608333740121562645477683341539427520707055963412760512368570895038939139)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece414_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece414_q852_oai
