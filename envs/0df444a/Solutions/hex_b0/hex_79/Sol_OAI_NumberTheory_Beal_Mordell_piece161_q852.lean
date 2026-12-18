-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece161_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:58.571831+00:00
-- url     : https://prove2.me/submissions/f89060ed-550a-47cb-94c0-e74cabb8fc40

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
private theorem piece161_q852_oai : Chunk 3815848572 3815852664 :=
  certify 0xcc7d1fa3f9e078f8351405536a3c668d98c676078916c73d1c5fe2dd04062658fb4831469a80dd2fd808a735d3b1cb44d025518ed1192661c3d6180a9ec5a45ad38c0ddb397995c0a7cf2ad650fb14575f2cb81e79d7ac5b6cadb774406dcf54ec1d209868f1b849414e38054558f4d0286cf1683641ec90f820277e81eadceeec42f0044f02183de6bba2478171e31d0f3fee6900ce1be2d7d30302e6dcaa92759abc58806cce6fb15d3f018a23df3883308788318c9ab207051da9de25d2ef68f9bb2e702c71799f80bf6bf2998d78e586b2631d590206c096d08bc9e69e48ac42d1eab0004dbf016c67fbbbe3d0936fc3472aa01830ae12391a28d39230897c5ce274571a129601d4f72088f5262dbb01467e082ad2e34e4482768aa014484d44ecf80c3921295054b86742753a8e00606cffd7fc1d758d0404e79db3caae747a3e5bae7eb602a06598b3300c933afd7a1c178b0c6f007498a9a077f4f0f894a72edd4776a167f0e2b037ca3818bf12ba184caad645bc845dd9faf0b07a481d35c5cf6e523fd3cfc04dfc7accc4b9ed31cb3f4aa81b5c426c1d74af34fd7995167d998b5c6cd6daa9810d6ecb9f6844bb645efc83fc32df2c7600bad7ddce326b342f0a223e119935ea7f67806ce54064de7b934464501198a8d34dbec30e84cb12980bc3edef8912b90dbb5763c60009a67b422c989e041077ca3bb56ac3224d00a85c0a0b528766481aba302ae3b0164f9b0c053e0b832b9560fa3e69da6a816273712d9c58ab4dd76619dfbd133cc40c192049ba78b64f2eb309e3e711c7a50cbf6da28188cb52a306d551e4fc04199e8a5ffd95f8f4ee9605802927b0370b32d543123407ba77a97da180a3897cad99caaeaff74bc6cd06bdd8fba481b8f71af13cc8575f41015ebc9e2ce40cd5ec6c4599eba045cccb771762eb53afd433db7b5cda8fdf36ae9a0739b44fd7bca314672cf973b9ca1763a2811d2c79e5a928ab33268e40fe34b0dfda381cbb5642733a01ae130c0b82897f19da99f2de80995df4b899b07f70d7701d500132e8f05bd2625b74996cf7b705e0f0b1c61174c0d9bd935b91b16727914fe5017f81df396f2c088b01f06f29565cafe501a172ed26616d1c091739864f44d42ddd90a2e246e08b7040d46b8908e49d184b32d49814cd889cf3c0a8afc83974ab810d5b6481903fdc7fc3eae57cb450215547d0a34a313dd807d89178c4c3dd21c77b8035c0c3473dce8e6938475d9e4a3c26477ed22603bfa53031518f1a3799db69bace6fbc0f662ec01046814402186eaf348ad664ac6a5ae3b31af039a51c09be80f11434d72c183071dc8cc4a8de4703b36f815c1150915c410a93ce52840402b2d6c0526e55314d4edcbde7bd33c47327a15a9fd0d5c6288b08f90f15ae02802add7bbea2eef455437cd38db72a5f573a6ed0c8e8d3c0246502139dc114fea081f59ffeb2ab0e6151d0c05a35cbc6f9a61edff75fa66b606aa9961a6183f136f505e94ba7cf822b82200a781aaa65869860fc4db7401b603e5774626e0665be71734f4b2e401b603e5774626e0599c3f9fc492d401b603e5774626e060fd883c7254191138cf80e4a74a8602e092f0210d2ad307ec41e38e683034181a0c0d060683034181a0c0d06068303115376d6ec668867ff6ad222fd054a5b0435b2b324732fd67cb20682feed13ad10ae3269bac2f67d04d65d6721ff5dacef58920682c7206d57ce1561d7990b934145b53db54c493bdc678e0682aa041c972e31d3f7694e3814bdc16df66bbde12a4502c18649f2c374270e8e0f74bbbacb926ea97230c1ca1a9db6d3e47e81d683e932ef452e76c818ba4b1389566afcbcf371146053c7ff5b3c9a8476bef63717af0b9955e55a1f1ac51d38ec00e449e968df284ec801747f84247a8db4eb414332e1bdc97a3ba0a5c8dcc734c8494e661855342d8d8cd14826621f5a20492af7ee7b9aac7414332e1bdc97a3ba0a5f1446a7c5cce1a5a5e794f84794ff1d312c8dff6581e5ac6a968c9adcd5de00eea3f181020c6b64926880ab3723854e912f52380be2e5f806192a5e67a3c270306bb6cf44df222d1b38ac989c94aa4343e0a515bed8196aedf597f8c678185e61c56fc32b6de06f4ea8ec1355b687e744300f8d6b4d3672f82cd3a6f649360ee861a9bed1c037b249b077430d4df68e01bd924d83ba186a6fb4703dde715b061d65f9d81aeb6cdcf430fde1e45831356fd4498964331b61d31cadd51755e7a1e51bfc90bd4175fd740f779c56c187597e75fde21e4abc4bf5b5e652ff735bf51262590cc6d874c72b754600694c04e7f86610b7b5b59034f3442abe303e271dd6b6076c2f05d09aa2b4bd89fa0d5438c1a0eb11ed49be89578e8fc05362763b53027e20abcda461669ae6bc8e6765df477014053711b50f7658af9365e6f4ea8a8cb161879e1058d490310a67427bec97639ddd5737c6f813fcff11b50f7658af9365e6f4ea8a8cb161879e1058d49029dbecd0f2497e77755cdf1be04ff3fe6ced448e3393aa4ed1a2d3f5a65da97dea6f4700d4d545d5893519ddd5737c6f813fcfe81215ad447a257c502981adb1769793303a0be2566411dfa3dd16d97fc94e73d5425e8b952d193ea606b6c5da5e4cc0d09e1b8c43622a84aaac6baaadea52e2f42b70b0f9f272fd118198aca4bf7d1a4807d340bf0f71b5bdba5f883e22bd3651331ff3e1e6517bd660d461a80040800017fffe7fffc800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3815848572) (instOfNatNat (nat_lit 3815848572))) (@OfNat.ofNat Nat (nat_lit 3815852664) (instOfNatNat (nat_lit 3815852664))) (@OfNat.ofNat Nat (nat_lit 13018508643361989052777793125009700042421597508828473142589356662621112018341018912985202642756966177248218098665620563140513894584606505685205695100490959084412126339835374746844879466288393762067347171001500821469012788836248040190254917824123680406184736030493969491102212819471785107473645298332527069927601945815272135079069622123822601257067139185268022340343492188558315083807567224233511357262883941046897993834827429371398302606349268204432465693414996872561856655727242041705686954574587027968704546451386617317116880459098942800448776618971220369315887598608548840555127711367657267178541016306832773496663541250785866917828572623024653927240662907596111445877459167035692713812983354733367698018865032709511790409357769588537160300164357270880918609444537157635600054357777443936891221265356617507430577793551172077018152298451823617733367724964043061379006368024996356783445525239971695191555468519428945283534392855883411136426234325775499555369559124704303602663675708747528780185790774036771630134848723921319317267078014543088539180230287208311513779141032022251869210295607965876136288317674023209938742464247807673594699344916055249135943329525551570704559227192270439809999388518316071120804741291430318759026820635749681721243379287835290526159871949804731096511107805275281608753416802431871475887105601802957469213887849780481511945946533143331737866054374977908017049388929066293224561387481615343944218410467258993942062499105195658430297339913232873526244005848396036757652583270850501389143953224507223226947286768846476547286894046589709687787415173120829487869351595774659985910674271918347150794017144933134980258868915117550347305858513230463072445585371138808439898050797014473048979200315304735371931499856491116112969207513128737727657877540125894731666785650928116706080817560273357411326224504223245331638485328585600345346030289755446523925057035137943593525470630290879197966529623494146277805551682902497359126852497402205492097354040480701265280654899132564747934743654941431382630344870217056348559055712097304340133823304826706841864879096435709662882015637138871303105510250629476425137093974812069249844221529379060921718831057582849473062110094861300216386500933276689777043921333176130901905221501602245898406308081073191930367696953676222605562061930721657238686985922219735135973095145588037755345773297476489647021587635139823137775123744857445399743055595893864819833803534957783107999596851518109118083848555665148367765712764264332500732060098917158974941366909030104365295637637035821505765488135346518218776935967050290700070450682746083652280298523787200530574728729024034810265762426486844428189033503300874855353508104102075476203186309936343216912724698013234021224688253065542841396984504918173500847631242952456940633415132514349699160317370965761523231651791060385795084615050207871319236953577967227286850572770696905399458748080410179548002441110029889589085476040211013928557702546285521078436113086983449663318741870941987342374298192207984593668720482576955975690024376659549417053857285045324540136256785499127317419600338615196721867400191031495998827518329236723784446804311618070576587937439209626551164024370898982884596614069845285526110476750060187927104202655948378807956227389113196979505268103536101144428075129682578796556597334905897916601837740088481821531638203377944104969773875340716194859754351467775973910969970626451914169028642113532053711920024439137698994657800109769866373974918322256581317827647259393280063711059055823087884598365323048750697765245006754338427455416462884054545658480438454848607630261643787513711445271484018216026008266670930545857503663989399059748070892294753706871622985453579162789279191245076749830050529069285345770655003701709547769849226501477428026342583634379540676013309644367726797210722751935147183413214730200986969706390326717435495080390432012566365335963483844013064557418072553794430201285364215437700731454797682359290631857607807410231171197088506903229230898173793690836006201158192636340044784456068997310967082938532802413844127227539150798361147464496321611298442969565843703295946326061582802928850704244715339585573113071532926614531568880673650779828789870934184780091237529549711339032907439283368334850879451020836872453924589403705763310712522046609384232803207494417720708277302884947756451973328865845488467177838204508032325046239190447672371435274200153888799492980096830878993259510394312275824090776229742999748123706498202936977269160196640780916699831613513162447397965044824735230026362238163358587736587005109674341133326016406181155796403995620924915590786774338397775955421812156470690754273276926411069042088428058331519215641486931441394828468805769070707909484897993575495998405869568) (instOfNatNat (nat_lit 13018508643361989052777793125009700042421597508828473142589356662621112018341018912985202642756966177248218098665620563140513894584606505685205695100490959084412126339835374746844879466288393762067347171001500821469012788836248040190254917824123680406184736030493969491102212819471785107473645298332527069927601945815272135079069622123822601257067139185268022340343492188558315083807567224233511357262883941046897993834827429371398302606349268204432465693414996872561856655727242041705686954574587027968704546451386617317116880459098942800448776618971220369315887598608548840555127711367657267178541016306832773496663541250785866917828572623024653927240662907596111445877459167035692713812983354733367698018865032709511790409357769588537160300164357270880918609444537157635600054357777443936891221265356617507430577793551172077018152298451823617733367724964043061379006368024996356783445525239971695191555468519428945283534392855883411136426234325775499555369559124704303602663675708747528780185790774036771630134848723921319317267078014543088539180230287208311513779141032022251869210295607965876136288317674023209938742464247807673594699344916055249135943329525551570704559227192270439809999388518316071120804741291430318759026820635749681721243379287835290526159871949804731096511107805275281608753416802431871475887105601802957469213887849780481511945946533143331737866054374977908017049388929066293224561387481615343944218410467258993942062499105195658430297339913232873526244005848396036757652583270850501389143953224507223226947286768846476547286894046589709687787415173120829487869351595774659985910674271918347150794017144933134980258868915117550347305858513230463072445585371138808439898050797014473048979200315304735371931499856491116112969207513128737727657877540125894731666785650928116706080817560273357411326224504223245331638485328585600345346030289755446523925057035137943593525470630290879197966529623494146277805551682902497359126852497402205492097354040480701265280654899132564747934743654941431382630344870217056348559055712097304340133823304826706841864879096435709662882015637138871303105510250629476425137093974812069249844221529379060921718831057582849473062110094861300216386500933276689777043921333176130901905221501602245898406308081073191930367696953676222605562061930721657238686985922219735135973095145588037755345773297476489647021587635139823137775123744857445399743055595893864819833803534957783107999596851518109118083848555665148367765712764264332500732060098917158974941366909030104365295637637035821505765488135346518218776935967050290700070450682746083652280298523787200530574728729024034810265762426486844428189033503300874855353508104102075476203186309936343216912724698013234021224688253065542841396984504918173500847631242952456940633415132514349699160317370965761523231651791060385795084615050207871319236953577967227286850572770696905399458748080410179548002441110029889589085476040211013928557702546285521078436113086983449663318741870941987342374298192207984593668720482576955975690024376659549417053857285045324540136256785499127317419600338615196721867400191031495998827518329236723784446804311618070576587937439209626551164024370898982884596614069845285526110476750060187927104202655948378807956227389113196979505268103536101144428075129682578796556597334905897916601837740088481821531638203377944104969773875340716194859754351467775973910969970626451914169028642113532053711920024439137698994657800109769866373974918322256581317827647259393280063711059055823087884598365323048750697765245006754338427455416462884054545658480438454848607630261643787513711445271484018216026008266670930545857503663989399059748070892294753706871622985453579162789279191245076749830050529069285345770655003701709547769849226501477428026342583634379540676013309644367726797210722751935147183413214730200986969706390326717435495080390432012566365335963483844013064557418072553794430201285364215437700731454797682359290631857607807410231171197088506903229230898173793690836006201158192636340044784456068997310967082938532802413844127227539150798361147464496321611298442969565843703295946326061582802928850704244715339585573113071532926614531568880673650779828789870934184780091237529549711339032907439283368334850879451020836872453924589403705763310712522046609384232803207494417720708277302884947756451973328865845488467177838204508032325046239190447672371435274200153888799492980096830878993259510394312275824090776229742999748123706498202936977269160196640780916699831613513162447397965044824735230026362238163358587736587005109674341133326016406181155796403995620924915590786774338397775955421812156470690754273276926411069042088428058331519215641486931441394828468805769070707909484897993575495998405869568)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece161_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece161_q852_oai
