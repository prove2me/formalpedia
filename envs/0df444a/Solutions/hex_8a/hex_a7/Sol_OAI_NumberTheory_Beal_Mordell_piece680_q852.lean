-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece680_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:49.382674+00:00
-- url     : https://prove2.me/submissions/284a01f1-460c-4f04-b743-894642619eb0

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
private theorem piece680_q852_oai : Chunk 38482972188 38510068200 :=
  certify 0xc000ec000e1a05556d1e8665d025c7031152e570ee2b12fff39200a69163634e15ec0a5fcb00afe6bf6f6bf28098419200124a95c4edfa856edd24034f7514593e1c38c998e01cf2a0b2883e42c87f6cb033ef6bacaa2c9565efb920400194000d1026c42c14ebe77ee592400e7da9b94076ffd102b96063ebdd06c196da611bb2402fcb5d034a40ad8bbd64819e9ab04d7095c2b0bb49013b93bc34e58b272a9e3806ca0e601d04737c994502000d200060b94748382a46891342f9a0690e95a3bf7a86db11c70348ff797a48d33667a03985dc4dbf8e08f2e9140b9f200ae69918ca4f86079bc376d76263ff98c302000d60005b382b23a7d6cee4626992019761fb68bca37989b324023e4c062d5574a3ce78e074721f69c6abad0edb1401fc124c3aace1aa6e0801dde9dfebb903106b0c08003680014a9cb74f5b2f012e25628098a587205b896cf18bc902d8f62e61d8d7781261803e4b7d6502bbfb322cc90377b963aea4e0474d459201cec5cd6fe6d9840c3d240247e23d227895067ff8e04250a8a87ce3f83c1cc7003f305a2dd87d20f57e38050ae082f5ace82cec1009bb0eee7b9f47355f804c4d9bbac7c1d324bc5035140b94c6e5ef9b8051ac2ca58c95b77bd03e34884dfad5c19b7a0178b230f669d80f5b43006a7c97f71728a5d5f810006d000265b0d8b9fdaf7f5695372c007170f84bd24a81a958e0497bf9d23336756e400d39386f02edf4bc7e06cb023bce8a33f10054703efda725958a58b46d79204001ac0008934beb9275336cacee3cb03d7ce9f6ff113ca6fd8a01eb2dd3ed2ca839a8d3240791139d0198e026dd58e0269f56cb5fc87e587c30151e2e6da4d2fd6a0015afb684cc89bf110400d41df8f3347223de803e1dcb0b707c796d0fc900ba21faa6d6bd010df81c8f20a7b6c050a987c5004b6c64f92a339357a0003677be7c71fd27a672407ae5334dcc171c5c81000690001fb7eb788541cb850da31c024cc6c83df020524c38e01793a82ed3706d9edd140599bdeacb0e2fa6f522809673b0f5e1f7ac5dc4500c44246e6f639b1358ca58038a5ed6b52b28e59c10001539c7afb3492c906e581f30110bcd2e13bfdcac901293bd2c4fe6f1001b8a07bad3092988910b70027ad1496a6ed4899c8a0161607ff0e74b89bb02000ce000374fed44dc8977bc5d82007df05573ccfc5b665324004b24b551a9c1cdf5e28068571b7982d0f3b9b0c00f7a5ac59150f2e7e080691210b21cb4b3d4190cd0078a0e3eeba4dfe67cee5802d42a3e64c713446fc08003280018800138000880007800058000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 38482972188) (instOfNatNat (nat_lit 38482972188))) (@OfNat.ofNat Nat (nat_lit 38510068200) (instOfNatNat (nat_lit 38510068200))) (@OfNat.ofNat Nat (nat_lit 45902530566336815475658800585845367007693521140372525889478391563590681372845230952674199359770288874462155744387282802220827208827918960582541417913913003427263072095310055750793404289875229588861704183209090182368654484334637018793515102648895111169071544732343123112307043088075132215520517092430596664936348064328419514613711480555938761285536672256709472042507573810604864267018991901652311106493234249050335027494494740151199744084658602020611011830119048888882462604407818524447904813914317882800910665085833357647103320391130769724186452760541253800537530753150218126645626328209141081031930055457466766325968072585098071832758228463812803788101278564922801151286101486246094649645470058160218353115108220209024904549244218842354307233613749605809159098059405808600855967199916542986958876447996344061357524714420954090366512170343935788117505067910061645470388448040336049237492138950918363311176211038980181234709039502155134757306192878259060161304683351464909098147684934372934254281412055845100409469251981662491266252719531273447088942916390837972852694387987037291405795154411209581462771378709542930128725570122961674293020087959224704670504595642770329419222021572168626844827533191513406323316759600959610474198839636059943340566603864829010185573539310125776681491750677420080944723231953719423571996346388476741016744163113273908527765684787546585287295708471062104034534924342349098945672558588585370463713327710733917962800384321615824856945870748948107784187977682704165826624689068733546729905017884584022864260589609807653857156173192207397612059507547956316272288291487222530864884164018792883820813493202280840871241821044610676762180280216663868956005536571140997114749433900112098638306855100570982418467941797866614981113619552643001914837735985840100597809827089587016527662893556591968585544222441932960764371908178310150579130753274840418871018959246035873534432352683037048618129502635484592902747028710271357233178356304171315714337606053750792541141190909250045179433985635305692961499013201335550507499864723849044593562153294763453856436998253448104607601586826074820027207774426003361832963959919003908145579474077402404232097769066285697413598622619656735621522371355835478700226789439571489727318857997321853368972550705349320859189257) (instOfNatNat (nat_lit 45902530566336815475658800585845367007693521140372525889478391563590681372845230952674199359770288874462155744387282802220827208827918960582541417913913003427263072095310055750793404289875229588861704183209090182368654484334637018793515102648895111169071544732343123112307043088075132215520517092430596664936348064328419514613711480555938761285536672256709472042507573810604864267018991901652311106493234249050335027494494740151199744084658602020611011830119048888882462604407818524447904813914317882800910665085833357647103320391130769724186452760541253800537530753150218126645626328209141081031930055457466766325968072585098071832758228463812803788101278564922801151286101486246094649645470058160218353115108220209024904549244218842354307233613749605809159098059405808600855967199916542986958876447996344061357524714420954090366512170343935788117505067910061645470388448040336049237492138950918363311176211038980181234709039502155134757306192878259060161304683351464909098147684934372934254281412055845100409469251981662491266252719531273447088942916390837972852694387987037291405795154411209581462771378709542930128725570122961674293020087959224704670504595642770329419222021572168626844827533191513406323316759600959610474198839636059943340566603864829010185573539310125776681491750677420080944723231953719423571996346388476741016744163113273908527765684787546585287295708471062104034534924342349098945672558588585370463713327710733917962800384321615824856945870748948107784187977682704165826624689068733546729905017884584022864260589609807653857156173192207397612059507547956316272288291487222530864884164018792883820813493202280840871241821044610676762180280216663868956005536571140997114749433900112098638306855100570982418467941797866614981113619552643001914837735985840100597809827089587016527662893556591968585544222441932960764371908178310150579130753274840418871018959246035873534432352683037048618129502635484592902747028710271357233178356304171315714337606053750792541141190909250045179433985635305692961499013201335550507499864723849044593562153294763453856436998253448104607601586826074820027207774426003361832963959919003908145579474077402404232097769066285697413598622619656735621522371355835478700226789439571489727318857997321853368972550705349320859189257)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece680_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece680_q852_oai
