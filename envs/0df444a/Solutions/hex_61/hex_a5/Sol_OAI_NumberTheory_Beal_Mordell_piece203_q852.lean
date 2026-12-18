-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece203_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:48.557669+00:00
-- url     : https://prove2.me/submissions/041e4a94-38ba-42a2-b5e1-639c51de2b96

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
private theorem piece203_q852_oai : Chunk 7535696196 7538488976 :=
  certify 0x1ae031a487eea302a7f096059d4ce00b79843d7db95340801b78019c819eb91a6d149c8c48ae68194d96e54554b972ee7490309248038c9a6beacf992058914fd2a77af0a9353cb02b82d5c5cbe804cc576381c4caf53fabef77dcb0c0a5a8308cc96b005f7e05188a6055e6e80459d4702c0bfdfc3f9bc574a88a057725bec919d720af40991a7739df28a0bca081626de3503c99d5329c5025b700af671c3e40762381456f7ee3dc49b52a8b1c0a685062646970ee8ee39604bdfc3f46787bee4f59240a92e12350ec00f4a57a48191d1ed0b1799ad26a5c902d267859e0260d39df805f6ef13f663612e6dec90276d9ff62abeb669242e581003fb0035963b03d91e68336920ef4d0259b05a97166324eeb1b6780e603b946f9bfb3c2f54900dd2b2b2ea9f8353dc8a055b6780f17cded27d9d5340a2ba02162fa04c2f468268180cfa03317458649fd49026f48c0a97c1874063e99a050bc605f9799032bbde4b031079d270f9fa9071eb92069aa6743115897c5a1140b8b1c7db9fc765a523648169bee8fea99cbacec102877396e168b7e6ca72381539f4356ab3b85854c502b36306517e37644f3a38154a7ed2aef728ff984502af84ffc9f008e7b7e8a051ae6197e75734393f02926a1c92750bf0f878a0532b42cd6c7e288a1040aba743845dfa21e8858e05808ed14c7a3a2f027c70289d762521997a1a664a5814cd8178cf8688b98c4500e6fd1bb2127b84d0d8a05a01b0fbb7c2a2302864b029d80f4b29c59317f23a58199b0f48c5905d21a1c490216aa8b8660f96af8aa381924fcb4567c170301f72c0bf09560a6468ae324ee48126372806f311f968a3ecd02564eabea59cd19d38de58182ba1d5b591f550ce7d2c08020a801bd7e63d9452758bc0e79648137a071ecd82fc1271d4902593672908c06840ddb29a04010c400e6cfdd4e248de63efe4847021af25c4e7cdd9a7755a58125d8035fcb0d210a0e333c09bdfb324074300d793e9605eccc574bbda6979b44cb02966baea498a7a30973a58117a54740da31aec6e149026b18bb213c4ba3947a89a05074fa70173e9fd550f4b02a66d3f79fc353fb66f920575687f04e8a57be179240ad68e6886f47bb34a860540050b8b2cddf6cf872407dbec3dbdd5a21e0a081361e5096e99f7b36245024b80f37792654c4c218136fc1645f026759e8d1c0a7f5d97ddea220ae362813ef46907e4571fbaf0c0b31e532e7e5612c87a8e0531559aeeed4262b50408b9147a5f23a1130886051ea88681e18deab6f3240999bd910a692323de90960553b5cf473854f7796f4b027f83d3761dfab644c3a5812a775c3e6d6a4d662852c09bb1bf826eea34e2408960498d07cf24970e30fd13340a52bbfdb4fabe83590f268139e1a3ce1f364f1f63e4d0106edf5e2670525068a3814147269a9b18c506c87d3c09d349718b7b8a1eded866811d636db56720813158b53c080226801dd80235802337ffd27ffcb800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7535696196) (instOfNatNat (nat_lit 7535696196))) (@OfNat.ofNat Nat (nat_lit 7538488976) (instOfNatNat (nat_lit 7538488976))) (@OfNat.ofNat Nat (nat_lit 21307046338993506767970296460285690323701847919943972785865957839650133771566767356798734043012891950338757457522886444022130387196818500034276441220867663790081835142148247569056322012518435032276333583066660796843470583389289920303586679665005876717751608998398577053948890192526849637085914349513492296890108164769824697739012458325939694166599882701228874203319748813170109869995072236812845958582996591983761771424916513683667754680086688238453863668304468412536263232475293910651011072800937909881775613895355393312987860285707852715452509550560964240821912795574325432128807213782500440161873898259596192929327779642763846300097482424384215399746379301782025389835662397434422438423111125463388652771044583833500103450660137283831753155350861297410735927229872202517242310338103977595268545967087179854030611116750341814915250940175257553319510732447813131519816170004085485163041842035850246065926234497126709234790311236295895884757225787055198435249828541638254640005911367276615785225295072499469345353796093743824801174451562955648345147084903087318830702725069003552791796843223383939163263801095657779449704147661643117018591410128072949218139135784313452386913292881280434331505537420573469218412798605206952606234583403695170929443490269157015919451312396039552935911776194008725457310756050616534239429013026452526862649118398275588988059891603819223543197373347233781922195412763796793827209787785728341161023644323734233728427389494465538793994195719355625110876721262840619293842625183279127055378972884605658849069061666075456857436343439510609463961370054881638376355960306700862771724095944999417673205633634905737665769740685640005538887486127009769935169749709256790698922591780609314931494101569265487670125298530432021692851302712135231144329056383007105673812867555158575224244871972121530026521181401134115767457506755567226378429417728179730086263882357672893269016619530049584314982813745541751084674940318525991914557338222791332649928598070651526310795960577095434064366824252732258892645081540144116121903405884494814467252949790149724584505908384068166704278929910364923222569367767485785371531512768251601791091543634524762711647276372024971663787458367319437801861554564866556973161205405392408192301016371342907579733439157593737233962293275367690824856070762832049596275428839790673243588986633644460753651563860848949101879299459997723289223696455715391156949669723397976148128931329871385146389196054528375555825974151261625745579638070994832232079315312181273626506765843975381994421112179228067345048509311383402944454247014208056939620062859714570521767575553) (instOfNatNat (nat_lit 21307046338993506767970296460285690323701847919943972785865957839650133771566767356798734043012891950338757457522886444022130387196818500034276441220867663790081835142148247569056322012518435032276333583066660796843470583389289920303586679665005876717751608998398577053948890192526849637085914349513492296890108164769824697739012458325939694166599882701228874203319748813170109869995072236812845958582996591983761771424916513683667754680086688238453863668304468412536263232475293910651011072800937909881775613895355393312987860285707852715452509550560964240821912795574325432128807213782500440161873898259596192929327779642763846300097482424384215399746379301782025389835662397434422438423111125463388652771044583833500103450660137283831753155350861297410735927229872202517242310338103977595268545967087179854030611116750341814915250940175257553319510732447813131519816170004085485163041842035850246065926234497126709234790311236295895884757225787055198435249828541638254640005911367276615785225295072499469345353796093743824801174451562955648345147084903087318830702725069003552791796843223383939163263801095657779449704147661643117018591410128072949218139135784313452386913292881280434331505537420573469218412798605206952606234583403695170929443490269157015919451312396039552935911776194008725457310756050616534239429013026452526862649118398275588988059891603819223543197373347233781922195412763796793827209787785728341161023644323734233728427389494465538793994195719355625110876721262840619293842625183279127055378972884605658849069061666075456857436343439510609463961370054881638376355960306700862771724095944999417673205633634905737665769740685640005538887486127009769935169749709256790698922591780609314931494101569265487670125298530432021692851302712135231144329056383007105673812867555158575224244871972121530026521181401134115767457506755567226378429417728179730086263882357672893269016619530049584314982813745541751084674940318525991914557338222791332649928598070651526310795960577095434064366824252732258892645081540144116121903405884494814467252949790149724584505908384068166704278929910364923222569367767485785371531512768251601791091543634524762711647276372024971663787458367319437801861554564866556973161205405392408192301016371342907579733439157593737233962293275367690824856070762832049596275428839790673243588986633644460753651563860848949101879299459997723289223696455715391156949669723397976148128931329871385146389196054528375555825974151261625745579638070994832232079315312181273626506765843975381994421112179228067345048509311383402944454247014208056939620062859714570521767575553)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece203_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece203_q852_oai
