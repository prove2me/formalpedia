-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece546_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:12.151427+00:00
-- url     : https://prove2.me/submissions/d2a4d039-436c-4c5e-a6d0-0095389f7e57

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
private theorem piece546_q852_oai : Chunk 26302151968 26318853604 :=
  certify 0xe620b219b4a8a1c654724024af9bcad6a3b0a8b8601a68ea7a18d244654b97285f740620357c5193d9cdc7e7273be784340630e2437d10369ca45c625373cc578cf0f034adc494503032d043ced3e4169f80727498bdc9c57e368ad2c078ded771c3e558400053ffffc001c3ffffded976dd43ff48d33dd4b035d5f1f3ec18a06e80e380f4bef79fe318332cdeecd00308a76b87c784a9d80b83d22d9fd75fa0280c901dbce3902455fe5e5f80483d3266e20a59e98d1c0de22d7f5d1c61227601e4b5a79114a19ebc935340343f37646d7c39a7500070ffffec18e39ac4d7f5dd8c692c0e2209110aa488bd5b0e4817fd0cc06bbcda5647f1c0664a69fef7b6591f88603ca1b33f1f5586d3b03dbbc9cea13922917a00c802dd8ce7fa0a050402934650e10d80dcc5e43c4ae01f4107cfa41ee736f7c5d10e8c57d00fc0a2381e4328ba15736087bd00ef5c20cf22bba7315669a2008b6b2879cfab38b93786d2e4a7dbf208603cda52f717246733b003045e05df902ab5a5565805928563ba0ca000e1ffffe67c1bfe41c713a855465805a440d3b3baf47e7e2d2c05da5ae45df4f50030e8e019653bd7a154ffe253f24094af01e76abf6901bb8e0001f1d9eb372e64e40e8c93b69a25bb887a080d7bcba2e24e6143e7c5018f6743a791080ba2a1803823387e2aaedbcec00b80bbb2907963f9e818d1fb85c10e1d096fc0e46b6e3c4709681988cf7584636e761ba253c0038bf5c664f19764273b2a6068656cca99832b36fd205b9c97dab5c97ee8a07ef9aa16cbf59f33b00ed0cf7cbc59b85e7394a781bd5c9dc02f28ccb6d940be1ea1ec31d692281989d1f316077eeeec031d8ef9268670abc74b853ae046d99b3c60feefb6f06d5a9b03c88f92d328a050ae5db6cf00b33800387ffffe043c9b6913356c100396043e410cfb537046e40800387ffff5d8791006e21b81f22a4818df8765ffcec6c03b4501b764f43232475994b892077008a0abdf64eeaa147025705343ed9e545e9618176ec351b4a479cc0fc0c9576b8610768ec9e81d464d5d49ba4a326fc09c321e77e1e2fd99e811009df67d89c864350c0d02e38e08581a2c1586069f66b04da65f0677794b0065a2888ab3b90100cd73a981c4a212fc42c84cba800387ffff2a28c18de1070a7427e4808e86a3e32a517bd18ec903f3df4dd99ae1f0b3820725bca65b32c3eebc3140f296d5c80d091ab8eb3e68071c6c06d1d9c43b74102e86ebdbb3ff30772016988ff5431d5ac5c3140dd790373be641986457b7a7e4e495d14e83623b37e90eb35471cb6baf78d138e72680b274a2dd5481acbb800397ffff800398002f800027fff8800017ffff8000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26302151968) (instOfNatNat (nat_lit 26302151968))) (@OfNat.ofNat Nat (nat_lit 26318853604) (instOfNatNat (nat_lit 26318853604))) (@OfNat.ofNat Nat (nat_lit 6370522802106634982979494189836592449849030546142380681546406942231617370334077183469554810398750653734437504931841649960179107606459644001855489676271946112205809736885859703356160603996245985394744547841522092819705340303678597218866652101390050347035154183166789390646889984417502509657468872635031993557183893235264597481431720270590280800475067705663754638173860504109540665286897182546955036386683650757775086683147738974964653281621280880754099610883899788133541653184667791608530403418865309914291234715252723832761574810828905970499330470174807767787381680658230750862645788714344020883736456462095055013805470108497226144299232964957269492232557678413857316646837766458697691910844564704695096166790955210932482128887804057587675656707509381788429838916588056346667675601355110955913956196711668657623179696692984075916532091102913386466057882719637904939896797540385152980763017540428891418651799594264650211789034368238422997787544015051139319031331776717133826970178472192662553579992261800526377078749556437145195895170436007598616607405959874676179843000659636076635469440399424454007976886669074377904932967542109147328031270316536125721235241327080576313912442607384153558371343381277368044160856192207712801008872801282626770712435481298978814045103239729533609511601667226021771145661461244284980718039709293466313850522073397319176596507666986460689939549328414096963682149478205612665841800761353872027432401252565250136615557840274834804393089524863584418750160903105419387570354559628215054762309982359700749648817776976342621326382047285797772126595178045455351968654614486083553251010192808861326683633049005602997221186567398808514484349001987942378419630894312939873714112370643693044740326530245302265995867729354852324241745016556690387314016990260837283533443167711083310242777056995216015747747989554100419807786493145757960547902349452155722392376525724305324701289378215017754679502887678982070985649746160742789623256603918691845901324749005140888100955263570317307826339450547802584119518318344844059381777721566246238382555741675703698411341547664162725932380410121657056247074935326679506511351422493672942160840889380681865464322734543776051771630365928724640237992770669075421716522317412816461308779636260742396101790622333397407831856431325283409079958286492545598530898432787499575554830802676961348253934682118) (instOfNatNat (nat_lit 6370522802106634982979494189836592449849030546142380681546406942231617370334077183469554810398750653734437504931841649960179107606459644001855489676271946112205809736885859703356160603996245985394744547841522092819705340303678597218866652101390050347035154183166789390646889984417502509657468872635031993557183893235264597481431720270590280800475067705663754638173860504109540665286897182546955036386683650757775086683147738974964653281621280880754099610883899788133541653184667791608530403418865309914291234715252723832761574810828905970499330470174807767787381680658230750862645788714344020883736456462095055013805470108497226144299232964957269492232557678413857316646837766458697691910844564704695096166790955210932482128887804057587675656707509381788429838916588056346667675601355110955913956196711668657623179696692984075916532091102913386466057882719637904939896797540385152980763017540428891418651799594264650211789034368238422997787544015051139319031331776717133826970178472192662553579992261800526377078749556437145195895170436007598616607405959874676179843000659636076635469440399424454007976886669074377904932967542109147328031270316536125721235241327080576313912442607384153558371343381277368044160856192207712801008872801282626770712435481298978814045103239729533609511601667226021771145661461244284980718039709293466313850522073397319176596507666986460689939549328414096963682149478205612665841800761353872027432401252565250136615557840274834804393089524863584418750160903105419387570354559628215054762309982359700749648817776976342621326382047285797772126595178045455351968654614486083553251010192808861326683633049005602997221186567398808514484349001987942378419630894312939873714112370643693044740326530245302265995867729354852324241745016556690387314016990260837283533443167711083310242777056995216015747747989554100419807786493145757960547902349452155722392376525724305324701289378215017754679502887678982070985649746160742789623256603918691845901324749005140888100955263570317307826339450547802584119518318344844059381777721566246238382555741675703698411341547664162725932380410121657056247074935326679506511351422493672942160840889380681865464322734543776051771630365928724640237992770669075421716522317412816461308779636260742396101790622333397407831856431325283409079958286492545598530898432787499575554830802676961348253934682118)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece546_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece546_q852_oai
