-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece350_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:39.558477+00:00
-- url     : https://prove2.me/submissions/c40889ea-8eed-431f-99f7-003ca7154944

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
private theorem piece350_q852_oai : Chunk 11580547424 11587574052 :=
  certify 0x39dc88fb4cdf13731c1001fab170445af0f31f816b00edc6cc7ae49764c902cf2ba97539e7c87205a5eb9e2e32a14b17184b01cfc2ae630a9eb90952e58072c106294e564d6e410314a5324e90f54f5978a04004040034e904456cfdc06fe91b6f340a9547c8dc6597cc363e96073817d55785a767a39140afb2ae9619855ec7605f4eb1a6187f78fda1140f2c8265fb926d7faee281744d9c396e455f0ce1c9025b89ff5428748c16c8e581309a1382d6b768563584d02002fe001ceecb27d4acd47debd50e580656ece6546fec732a45032777a32af9755b7261817c92aed42a8a18fefac903143a1694df749a20c8a06b23b09af6a586d1d4302f23ff733c45ab7c088a067a9d9b1fe8eca6959140a294a5e81c2bd9e2852481bf749fced11dee79fc501f1305747d71688a88206f3b5b1e3663e7907712409b5b91849a9cb38870d9604d5b88b2cf27fa1f489240a7800dea1b3961ae2482681229ac3e37c0697f35412c0d08b5b77a1b93383b064810018d000fb74c4836a5e2c18d4635cd032c70defa4888ff3e38a04d7d9596072b1433f41240dd8e7c7314de5d36e0802ce3374d1940d3b6fc0e69c0ce4123f4c208e28164b8d8a2b1e4f80bc103a1a29758b26c7e9428a062041cfef74344720484b02003360021e8793da538bef04bc2181453803ece260c172cf5cd0239eccaad7578a4478492041efd2df42422dbcc2f240ccb346edba4a260bd88e0701277aa1a1e62edbf030c135473dccd0472068729f176fd3b5b724303fea1070e50c7ebc282038f66bb799d1bfc3b02e72d7956762d04505d9205ea585101e4acf5449140968a5307d830ac65948e06d1d3a4ae5ec58f36c6cb02851a99cefd1f9b1e4a89a04f90637f36da3fba4ec701f6488c383b19d1d32f2581001a9001255689914962c8de3c4decd03a7854c9f5b345afb2181bf03ffcafc87ade84b1c0bc6ee0e935d8bcd5e8162b59e7dad5e6717f252c02d79db880ef6172f598e0149d767216dffe9c99140800dc8009ca19fb8dfef550eb4acc960406f2e39572f0d08e7b240a82092ae3defd2d83e2481eeee55db42affcb814502f9e5f2cede5df205e181444e3721198cc71d04490280c05c4b949b84092181b6d4e7d5df6001fc410312cd8077bd46b4a21092055df6e175e7961a9df5240800e3800a66291f403882cc53def8e05e3a12c1c30ba4024dccb0267ebdcf9c2b71be118a075026287ed6ed3cf5c3032f4f75277f5e16a3a1818c2ce93a91a06b315f1c0b41563426ba372b6d18e067cd119f9d144677f72cb02003ae002c21e15abfb1506355420b9a06e23cbccf3255d93a1140cfda6e1e51714d18cc8e053a670439db35878cb140800f3800e97ffe27ffd880003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11580547424) (instOfNatNat (nat_lit 11580547424))) (@OfNat.ofNat Nat (nat_lit 11587574052) (instOfNatNat (nat_lit 11587574052))) (@OfNat.ofNat Nat (nat_lit 599286980301898989829931550225619162849419103921542792988628019473446486509712043958098202801661308490949525442862717981036148844063526613698434020914867535246830984095224622156839099003585686588122783040068290533956640696321346371387530775996368866615929033912632629751785524617538134048523560371111111561227599756228433878038636159624470151229376181334313513735448203276277286949265163633362911430177286603140082764309942686982148609285718907619655115642509403478953256962517258042638412085118821328842922392216746036267840739782707174873962623717649398784391188313080911048726053795539131230977731074049480304831336726618454556204257354849129595049064898728473414418575254707095612997398787416587487648633232584101495757595797719291220314561192270041902971595777714994119340465357100933779405804021092618593360767571495645653652082803958029293509630453103863319381121599633798475564037629500282663413160678400284120356141064463193077958815050812604708757458465428211698423815575053828747215902546366029089752830623961481937067120062686723934287718580214184163735721336507814258500609073034531881600076541411147180350263967954457494229134346568754331761884923721331104753946509256371464233213347589331347087722049718855738573664428416375894458513527008459008619431670672716422839424756811177638471920784714724030960357103718458756253175072306231233353852738683632527155875462252337023042936688080306424145467201741928226888467420003244344777558867294661836028213892481604579630991686065569345486876913769924678154722704975956375589607383849288243823810979578269750638317426906550380337731170111619163818035743826232831795402975263477795409928080852906361097720380466131400236951730915810055771245211379945734838018980819184721556019735088057184268888071602495558296744753972727345139409065075752221902668902252590402255007086904141304273269452510798299575379344219425788145141463812853091125451279124457187866252311425708398809238092954947202831695276958869994248368703703658136074221927975970756461311027388342890229318963732259683637845211574202946816189737455505686424409781268260512077139327079402934750170139692963908777656200900574258855325466029624701357522870984580645653628105009313399776667043398258222630792318463459266062326518085177626277514304445898147146090998902730845764902821260484441721091742921334414291789248836730832114018724899433889243421457129762074131925882945311731643580418) (instOfNatNat (nat_lit 599286980301898989829931550225619162849419103921542792988628019473446486509712043958098202801661308490949525442862717981036148844063526613698434020914867535246830984095224622156839099003585686588122783040068290533956640696321346371387530775996368866615929033912632629751785524617538134048523560371111111561227599756228433878038636159624470151229376181334313513735448203276277286949265163633362911430177286603140082764309942686982148609285718907619655115642509403478953256962517258042638412085118821328842922392216746036267840739782707174873962623717649398784391188313080911048726053795539131230977731074049480304831336726618454556204257354849129595049064898728473414418575254707095612997398787416587487648633232584101495757595797719291220314561192270041902971595777714994119340465357100933779405804021092618593360767571495645653652082803958029293509630453103863319381121599633798475564037629500282663413160678400284120356141064463193077958815050812604708757458465428211698423815575053828747215902546366029089752830623961481937067120062686723934287718580214184163735721336507814258500609073034531881600076541411147180350263967954457494229134346568754331761884923721331104753946509256371464233213347589331347087722049718855738573664428416375894458513527008459008619431670672716422839424756811177638471920784714724030960357103718458756253175072306231233353852738683632527155875462252337023042936688080306424145467201741928226888467420003244344777558867294661836028213892481604579630991686065569345486876913769924678154722704975956375589607383849288243823810979578269750638317426906550380337731170111619163818035743826232831795402975263477795409928080852906361097720380466131400236951730915810055771245211379945734838018980819184721556019735088057184268888071602495558296744753972727345139409065075752221902668902252590402255007086904141304273269452510798299575379344219425788145141463812853091125451279124457187866252311425708398809238092954947202831695276958869994248368703703658136074221927975970756461311027388342890229318963732259683637845211574202946816189737455505686424409781268260512077139327079402934750170139692963908777656200900574258855325466029624701357522870984580645653628105009313399776667043398258222630792318463459266062326518085177626277514304445898147146090998902730845764902821260484441721091742921334414291789248836730832114018724899433889243421457129762074131925882945311731643580418)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece350_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece350_q852_oai
