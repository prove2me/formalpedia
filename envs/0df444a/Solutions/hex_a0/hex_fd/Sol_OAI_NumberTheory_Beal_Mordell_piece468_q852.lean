-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece468_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:41:29.565013+00:00
-- url     : https://prove2.me/submissions/60e2e5a9-a99c-41d5-ae83-a43ec9865183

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
private theorem piece468_q852_oai : Chunk 19249069084 19256576909 :=
  certify 0x135743a42316e61aeaf2f77ae070bfa5774026432fcbfee203be4028b87b3e5802ea4dfcf9b49fa14fc08001a7fff4c2fbe1f15516adcebfb9601a158c23f01e4e9a0aacb00c31c25b67a8d7c7fa6381b70ad5f0d0351ba18dc902776b65aaec4c7b87e180436e0d85d36dd873b0c09517d80c2420c220f86045e1b2c27f642895e0c703ff1875a3f8f6989856380aa66d8ce1b2eac0bd030e83c4fa2c708cb7a06618105719890fb700bcb6bb96c95c9c38ffb9a01fe69ae282f6b97fbf014ea49f4cef8dd70de6bf6981867b0dac89af4edbc0d3572f1bab6951a9164819776aa3ef6ec0e3798df8b5960290cb43d08e36db338f529c1bc0fdd3080a8d0f59d303c2a601b57778969df5dad2e381273633266d3407c2a7457da806aaae081aa02a878b2e372cdc9453988e669d4d38404f8fd587b616da29c142be2eb00fd35d300f3982142ee7d7771dfdf4fe02daba5c4e5a2cb02029c0877939091cba18120135a599b4961d1c1020010dfffcffa1a18bb526552565f92074974df6ae404aebc184b0331a86013123bc4dcf63802d6fa47ecc0255d5d31c06916c95f595157dd4e8e06f1a637bd96c63a1b1140319f0173b91f1e97208186e39eac76f41bf6fc0a105fa7f88290fb97e070932373f29e6aa327140753abd0f9110af6e076252e6d9bb3cc7c7984b0303c66cd229e9c182e181fae0cbee8ae8e2c9f0de9d5805941c00b0063ee0863eb5a12f710f4038490870fb0d30334e542e34a006db761d3d3c2a9c9e4e5c50c0b88a57fd91745881841e9b0af53c0eb90200109fffc685b8f58c77dd24cd5e38069234abd259c06d3f71c036f5a754c6bb26742628066f4d8ea81374a7ff0c00f8bce9b4fe891fde81d4da502abd7c00f7c1030181d7021996795bb26ec0cf4dc3fa1f61c1cde8100084fffdf35a989242ee342484a52c00d8306acc8085445ad8e0536561c7fbefb053b3140bd18563563e51853e8604adf430e5e4a98ed15d240f2b3c494b12f0675e81899f2d1d582ef7bbf0c0ccafeba8214b4e2995d0122ccbfb4142b49c58dcf616ab4b4e42e3404ffeca868f86fa20333de4be0fcbbcd3f3c1a22904e68d610e8607c025488248be3381bd240c9cdf812427c2d177e01f703c97b01c8d7cc6533402d33b42bab93d5fa7e05e1584860bb54999caf4b0200109fffb40cb44858f0ef62f77fe581aaab06827af1cc468632c080c536fc774a8ea9d2f96067a71109b4ce0b91045cb00258b63c860731649459203fe9d5d1470eb350e15240c8d6d4950841947bf4e481e7af7c60cbb0a7f76c5015e764da5eb0584792181cd6251473ea37ab6ec50260ab1c999bd1df6be18135ff0c34f2d0400850c0c1be2b4951000cc6f860739f3748f7d46ced7040d38722e2be3520a9f9566818675b8cd5b385e46410003ef1274e2ee3182dd92064595f01e4518bb6f4080042800197fffc7fff580004800028000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19249069084) (instOfNatNat (nat_lit 19249069084))) (@OfNat.ofNat Nat (nat_lit 19256576909) (instOfNatNat (nat_lit 19256576909))) (@OfNat.ofNat Nat (nat_lit 625344698410171157416390710880448450389302728159017298625877728913319178973165816117973813013805829928870715445608468014446502639233581596117117991937400861253427079791017932407940444633047898309660103263032142668673327413616862702598154821623206138632791833090514189243157154095784308423211741423224374908941488534693279837648038955138306360048059349472449367988243722654368398457081520913726327580356160978797719877544504893920381192789542339214986877009394056263572834909389492478041167314487893833109690823482484888492437818647201720277193410427886137230805102543658783847980085184002664288443558863041590600134457679783370155003600641652843725833629430944916789612033898165469972098960242574874137076680107986304857718247532935938070147644148542122214357557869654783964189615242212038939697300066174321723500975732476260253508244157739112645587729050843504358269315491030871109433785193605788393494792876469808755085659570152822158364968701166050134325548806901620483447683153586853093240712597232332856463108864327054794622975744918918715102930287923386505102798130514611465295421119640795071793594669403700366674936627799994769363561685746581667788338216626110126608887001895145472962001384889438785047703394959641449629474728176355798097957698817714035899906955546493248549655622351071193492481171091296294316492145301362589237440345481264512736085036747411927740197894046435918594768003634566216704476418484950371583171139790670454588132223597736600350745055986462560844816908650301249150215811395280552211377360689921889649386414608396381008110347263558975621608881841873830792294781458902297013753717517399398244593107902039724745538221859342662220217511464348617557146941768672866317314903549583141689550501525111844060376578337821805848731714911861542447536154232622096696874457634723394006454190501153152185138662478685285087463525049585974161821927104600471745942813005891127468144155900175561087630989611844506102902537458185692227958615182409535087661187163400648796959684941240604005006128098837524195121926584566704636334705726628301501993159875999728605541731668529645094370542975743735901634684890475541123283605306566562652029704336559697859634126794820078402557916599097671856472271279538352878992948285103349296746908821110135984847053432864757372888702492527001663251730162386614278894374202556726656797425114540024227872852364506967716166382529371384157027377148668793502888543669152609133077723672135225787447060550592257421376229246856305525478651204181343087988680422694795707138392241057558114151877162247988573634564) (instOfNatNat (nat_lit 625344698410171157416390710880448450389302728159017298625877728913319178973165816117973813013805829928870715445608468014446502639233581596117117991937400861253427079791017932407940444633047898309660103263032142668673327413616862702598154821623206138632791833090514189243157154095784308423211741423224374908941488534693279837648038955138306360048059349472449367988243722654368398457081520913726327580356160978797719877544504893920381192789542339214986877009394056263572834909389492478041167314487893833109690823482484888492437818647201720277193410427886137230805102543658783847980085184002664288443558863041590600134457679783370155003600641652843725833629430944916789612033898165469972098960242574874137076680107986304857718247532935938070147644148542122214357557869654783964189615242212038939697300066174321723500975732476260253508244157739112645587729050843504358269315491030871109433785193605788393494792876469808755085659570152822158364968701166050134325548806901620483447683153586853093240712597232332856463108864327054794622975744918918715102930287923386505102798130514611465295421119640795071793594669403700366674936627799994769363561685746581667788338216626110126608887001895145472962001384889438785047703394959641449629474728176355798097957698817714035899906955546493248549655622351071193492481171091296294316492145301362589237440345481264512736085036747411927740197894046435918594768003634566216704476418484950371583171139790670454588132223597736600350745055986462560844816908650301249150215811395280552211377360689921889649386414608396381008110347263558975621608881841873830792294781458902297013753717517399398244593107902039724745538221859342662220217511464348617557146941768672866317314903549583141689550501525111844060376578337821805848731714911861542447536154232622096696874457634723394006454190501153152185138662478685285087463525049585974161821927104600471745942813005891127468144155900175561087630989611844506102902537458185692227958615182409535087661187163400648796959684941240604005006128098837524195121926584566704636334705726628301501993159875999728605541731668529645094370542975743735901634684890475541123283605306566562652029704336559697859634126794820078402557916599097671856472271279538352878992948285103349296746908821110135984847053432864757372888702492527001663251730162386614278894374202556726656797425114540024227872852364506967716166382529371384157027377148668793502888543669152609133077723672135225787447060550592257421376229246856305525478651204181343087988680422694795707138392241057558114151877162247988573634564)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece468_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece468_q852_oai
