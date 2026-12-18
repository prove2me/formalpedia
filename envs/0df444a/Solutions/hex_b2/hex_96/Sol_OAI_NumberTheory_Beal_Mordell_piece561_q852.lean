-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece561_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:54.03975+00:00
-- url     : https://prove2.me/submissions/10b8159a-26b0-459a-b855-345a25116c66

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
private theorem piece561_q852_oai : Chunk 26743008616 26757836901 :=
  certify 0x675e2d3b4e1b77700e2381a79797c0d30bef4250c0781be3849f4505f97b8e019ca97a9b8db1a8c3f004b0bea6cb87bfd823672b2b819885e8d16bb9fab8feb6a7640469535105ba38017dfcae4bfd690770344d0028478ec5867461d400133fffd8dbfe71da8cffbf1eec7018d435ee6f25932ddf81a95b6819e8d12469ff1c02fcde8f7431c2180298e014741c8d729833e6f40800327fff978ad9c669e41973a99196010630eec04ab718e38c703e05ccb54a5222d06e8a0273e75fb78d4fdd7bf0386152f3212c8a5b54b65818c7edd9ed25aef93d03d28e7d1cf8d60172063cf266ed43a0a7dc1733401aef6ad720697f987e0020210e6a0091e5c3a4cb038a967f0475b5124b5dd5fa852ee315ffcc4e6f2f37292b191a020bc9f80d2606c75a6010c8eebb2da5bb2e8f2cfc2c36768d43d0f92008d01b51cd0e00323040800317fff83d604ec037c804fdce28169d6faefde44567386c900fe1f85c65d2cffae96381d07812cd037799eec10308286407e067f3e658a04d6af0ab7828d386a514003c595fe90ab4fc160819db08481aac8c45ef0c014c8930e89d5d74a6081662ac5bf0e3f35f3d00d07fd028827e9f97a06c30ccc35796832a954dcf03f737d38d8872297f5bbfdfb0abfa02249861203b2545dfb0e56cb1b57da4ee8f27946980df4c0e7040f66b4fb41fcf81ecf6c3bd786b5f7b0d359012671387b09e0986c9b8d46b8e41707580e146fb4db201aa91b3c110e7f0e3f3b6d13df2ec966142e2805b73c3359fc4af3902000c5fffdea058dd5ffd6b2b720612f3432d96e07ebb0082658d012fc03417a0400183fffaaa2b2d5fbf73dc6cd712406e7fb48a4f024ea38df9600864176b1d25616a904703b60ab711ba72069c2d9204084ee29fd70889a13c7013871330bc7f9ccad6181cf798b693f39ac7cc10323615d070d67b33ee1804287b4183109db2623c901ff43c76ec6512a3c58a02d78e1331d3ccc6f67140c0606776c599c06a5c9af40d1be0ec606e7e0537e0634872371e298817acfcb03b532322c62018b6df8121e701da9495dbb66f32c069944235cef1be6de8100060fffe8470aa84378b07b7a72c903f1aa8f95def8c0fb4a381c792a799d5df12b9d0c03b56ab7c51a3b0d78860229f9c412afa7d1a2ff2402758b12d349104077e0641d25ded724ebed5040e92dd2cc995d8b73e08100060fffe6e8d68b5932ddf5429b1c0dfe034eeba0ccb7d93e48080c0800317fff37fffe7fff580004800028000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26743008616) (instOfNatNat (nat_lit 26743008616))) (@OfNat.ofNat Nat (nat_lit 26757836901) (instOfNatNat (nat_lit 26757836901))) (@OfNat.ofNat Nat (nat_lit 12720789556533104924555421739978485069296522812300713241385868804758466211733496401989346731342804624831426103412921592884238011915226013559088033391082795996450772619984128814737831188844718073586858290709960773360135915882119029968377253476598427338242988772867314439947235935919514072369640084419558586005225703312042368163160497671867581579219237725351625006507426105823464832705216331833209938892303379526027878671828749871487697775599258257751700500665364705404105984319039396333652135403089175745735710631265099444079134262330470332246888915799835062548584300548819545925744226369594386300941192045797079037493162442889438688543086251719176150077756014420603459303141732722766214358810923721536396591781021863409067345655361295931100335618121641042181996779552330211630064719912758120085363191006823568956419086572226183178844439513884588367934773400351882139058726978965856217651222142599475695726591330168529162315381213436593657236944272828628139077145416733686970428280964875339992646045537350277812915161608811541044405071188790133444217756425553742516652901623390202393409575510897685043699184070200335544226666579408922539454466767965602370187448842435495962580138443226050528408337884644410347954382353933939759423121058431131221980547341558166428926174046085660991557341541805925707195200185461096677362494024748916493615652216629606962122135614933476127937480213585938557083887876630928452971148951432905953808867902995655532364593866334769400457239604419342110363046717382758753101095326020855432844737681148863893670428817471514081897464679866438646288124948505516859444429420233663802116615892883068183459072182595792501350255687010073913678583894059124547588788884987709052449209918677316850628217353004785934031305760228044196744108602192260549072925124772506690782058001782267004206864044657020193642193066572531889406127922749420846146895783502096415029512480376667239663631257238293948067622931300861140781166248873422635465239261036559933915002045453641603481870868900523980296644884764978147443122610227333271082896692946721085567329776901494750322699871722149452697495789723962367131097129459804120506285610495274731254545464872686208062735971685160330391533912070) (instOfNatNat (nat_lit 12720789556533104924555421739978485069296522812300713241385868804758466211733496401989346731342804624831426103412921592884238011915226013559088033391082795996450772619984128814737831188844718073586858290709960773360135915882119029968377253476598427338242988772867314439947235935919514072369640084419558586005225703312042368163160497671867581579219237725351625006507426105823464832705216331833209938892303379526027878671828749871487697775599258257751700500665364705404105984319039396333652135403089175745735710631265099444079134262330470332246888915799835062548584300548819545925744226369594386300941192045797079037493162442889438688543086251719176150077756014420603459303141732722766214358810923721536396591781021863409067345655361295931100335618121641042181996779552330211630064719912758120085363191006823568956419086572226183178844439513884588367934773400351882139058726978965856217651222142599475695726591330168529162315381213436593657236944272828628139077145416733686970428280964875339992646045537350277812915161608811541044405071188790133444217756425553742516652901623390202393409575510897685043699184070200335544226666579408922539454466767965602370187448842435495962580138443226050528408337884644410347954382353933939759423121058431131221980547341558166428926174046085660991557341541805925707195200185461096677362494024748916493615652216629606962122135614933476127937480213585938557083887876630928452971148951432905953808867902995655532364593866334769400457239604419342110363046717382758753101095326020855432844737681148863893670428817471514081897464679866438646288124948505516859444429420233663802116615892883068183459072182595792501350255687010073913678583894059124547588788884987709052449209918677316850628217353004785934031305760228044196744108602192260549072925124772506690782058001782267004206864044657020193642193066572531889406127922749420846146895783502096415029512480376667239663631257238293948067622931300861140781166248873422635465239261036559933915002045453641603481870868900523980296644884764978147443122610227333271082896692946721085567329776901494750322699871722149452697495789723962367131097129459804120506285610495274731254545464872686208062735971685160330391533912070)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece561_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece561_q852_oai
