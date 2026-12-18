-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece237_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:14.718052+00:00
-- url     : https://prove2.me/submissions/64a33298-84ea-4921-8eb5-466895a83948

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
private theorem piece237_q852_oai : Chunk 7564949244 7564999536 :=
  certify 0x15ccdfe4bbb3135b87e01d68816dafc1320db43037863e68bbe346f13218156e9274cde322d0d70c062a9f838fa128606a08033fb1c30dfb11f3901e5aeeb4793b74bfd820412edf67b856e7a2d4301a0a1d96e1131bd51f817216fdc38092102b4103bab912b5db126edd80f79f9993a4cc4df941008ace5abf067c52828201784969220845ae3b021a9d32f99d4d9a65a18112dab95bed88f58241030c6c06ea500407388205932ec6260e122e4d040805ff8c1ead293aae0816b46be0324480340fc0642277a18d36d0eda4a480ea403bc5aa4fd4fd4100d45eb3cede3bd7921425813f67bc61883d44784101c5d25a3afb541415f81182d3bdb5999f60cfc0840b12b5d3550cbc7e06829d627fb98654e40e3fc3c12aff985d89524816c0bc417380b5050fc0c48530e059a3072411a4810333dbed604d2b5efc086c71057b4fab009e80c9fb094e63d5f863d02659a6adcfb7db677a0556a24954e028f7bb0203af613171692da1409205dbc10dcaf41643703398712a3fff65a838a381cc8d1dd56f0913500a8012304f5e8b85d80b80be11ae0e4040ebf1e8bb6c08eae44e32139f929e7f8ca8a9d31e98b3503a2c8f169722861b817d0ba00eca9b3fce30c0413d17ab5a6ee322629bd0ec8159e8b61495f72feebfd70733976fa30b96c2281419597f2a87333501235d42703bfbf1c1c3a9932d8116d5666745a0e34fcdd8c51b8ecfca08ae2312aa048d9ad7c20e3af36fd36ec2ec159757798eb7cadb2062d4e36dc7d5fcae3ddc37c6fc6efdd6dd6836680aa216b86673228393364855c0edb84fbc4714786de7a249e3ecb33c83d49f53405e99bb35dfa1e4c67e024680097037738f991a015302da6ea5e379f789b7bfca9d7f18f0fe2eda192c04cae0cbae488c0af208092df5528ddb6b9e52bf6f95c0bb19573de59ab1a7ba61047979461d4f4f0c045ead909bc8c08515d5c61ae02f7a8facf07bc2d3c4540ad6656389522f439601b8b2bd51f5f78a6ad4cf05700eee505d70de161f4ede70e9674eaec065c4b010f8407b8b6e2061131108aa02790f0ed77f50c3ce2cfd348c95c49234da4806cedb7dfb3da248639ed3c0599f19e4f4d9a65cd784b00f6e5056593ad2409df7151d8f2859867e0248ae50db96001d5a19cb030d3d31b85b36869c13a1c4fed2ef9c5a5bc70212bd655e3db971b5f8067182814395f21635c8697d903d9e15cf703557e75796989d05317e57450141f08b1b8b2b0a62398aa201e31f7c94f4a38d4e1739ae42a0c682080a54b37eed56338f97b8205501cea57f1101e061c59ac74948fd267b9931404738db685d79b0fb07a481bb19aacf140cb0d988874081077f2b9f7359a003b595d66ea2db83d0403ad272a07bd28e2b14309e012b2bec518c2b37da2c286f7f252deb52280fa47a513003aebf8fc0be7df5f41cd74660169db426ffd1041a3a47013fc594a6116cba9bdf4a9a9ef0d595490082308b8419eeab69f8088ec1bc2c66c5204762f55503414452d37c62269e994332d2c79ac0553a5240aea7878c65f9665b59b8ca85d9310320f1c0197c0ba27809d8237e0278f77e356c8366d22e44f000c5e919bd8f59972053bff28147e8874c703bae4c40fa82a6db7a018d21c1213c7b14ebdf4b0301bf8c352fd598930cd1895dd1ddf5d0408152ac2baa2a2d39e8054c7f4297db6e54974500fc71d3b52f95639433eba0cd85413ee4503910f5c75df35d1b8087d0ffe01aa46386da49032f38774dbb155dcff09ff36ae50b29cf52c009bf98399f9496dba080a412d93152d810da892fe7590315aae5c65ea945dd7c7d84fe6cddb72db949c051029618a199d004996a917fc90b9b212f23c10167bddb075d516e14c82617ef6d558b644b03f86b0a62ddf49da2ce38026c52ced755043abd013ce675d69510cae2e1c38fb207f0bd91395dd1ad3c4b0736af7191e64cdbe29e0188727017ab7aed118175e4cfd7c85f7a068c2a4beb3aa2af2ee7807da3200f07e03f8fc2dea6dd360e402e5177f033bd6b7318c2681926b775014e8834e4d6802cefcac97f4c218019b9309420ab035f87da7290caa44e1ea200fadcce2fae5fbba19470083f60ceea5fec8b67029aaa0162fdf042979d1ce3d48a918bc3b276317ee5a6816faf93874ffcbb83a8730a96e5a4ff668601f4e901ffc927800718000d7fffe7fffc800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7564949244) (instOfNatNat (nat_lit 7564949244))) (@OfNat.ofNat Nat (nat_lit 7564999536) (instOfNatNat (nat_lit 7564999536))) (@OfNat.ofNat Nat (nat_lit 14930949307799331304024810192749754450630854013371481130520741485440977816001057730056204422173992959353168098810230336006654281185945384928054333133547034514018030967718652756575915231606480224468810543743310792695337911087404106421577019032566829981456315572446801055404719267782481742319051652070065187652242337588033397129912318938275660430429374370385608868404547668740458533098723834423463518395050032681318855474364411142538942504671841796111118746963872664198245347097955701648704464525878292434729848245305659167228624886451762125636171793802369248536662731064743445808019531340321210744204175263173900258541713497744012966590400978558969475612850922297227986795789423079873799811547896716346884506664501751404970514955024417888012644559975202588957282900844188711753942355881422653157509203394094974321171351764946351786209098429179827189056194135416356735160607445081416038079287196663228742741159198476865882697503375688843992517025310159140227413390667790200981672332709318414587500708660507811176154913491699386530991988816975972106269869724774922524925671302017994799377019463696741670655047125433569469638917279842394330577042682263717910453158847215914330843833147634552800416805410080682867541761400893633457665093927937900850724158868979360180184576333418960528007740666784397347328112528548877222330751327362397522320557300633247744564008442792389485136507134823676282709214914838300283549390573793024168384974492056000223677037632942810124403211442624893627070473256087574662946205006369651695446054391258599962989131994134808458970180096949629044716666144230794533005012226343965440308268151095979270115373994359065600774882016253938084387895839974089299032033078671595589513735494391921511199062661282889752432986924408898523576233982252848630125863203625725001935408637215843975647365321039975163493496905023555788761213610343251999435277628176894965886050079199012809139225288929290921862996233260792638757412960433179480115347050476458516823348485793391400172572136332882490511981104156214709346871797507414082926777998711921750954588376704426981111450862371714660334545571926460284119463194818423252377218736956913261222998482767132378125181314837145539674141514378398164375894175150298177492732511071903310631932267260312539784646216143175644338542690656074142892874289031964742110470796512465626746025300424919149620505918083853850815769833707738022158977826514319397360898743109912542910812772761980306310003389357885346925771025166897565873355912905365760719052903768145308605055471018859013875660980142881742228998305819123696204214281411217803502584026411623556329171899232042766356425790513030189726739985823602506851747043714422497678837024661168204025196090022364817137862394950220052233524478488787933887665259364265820541880370792855311160554242660857797164256873406518407266700768403922150761533146145291780830188861908675353622603041214824964217942872324365955475444945890819625991677577185883009978659731858109628703991854745606639712894134895241370375188570937314599119217556230336638367829268341971758975836307806208099267612006033337615673236810516541030584913295089557061873115946571240659428736932867274139279080124236938230521420650816218627413742010122586744720653990099489885959069806511773467371465184874678253076503136167546930183600435355897379823967120230976615441029328829272064233459657732479950042383479743517834279730166207943670089806586173462748863629212218546851031900825923746385216185800950325665294398269022070497690527866600258987402186026294668841334531290974777459085698748622624657647688987608617544326008594385354704064345211779412749802223284516770215539819729135381413808025421966670916574951277982492358213849491204066147964652839061555092731215679159053531359353098215788716008528546468088433839590578000891182928260528027594526802805522433) (instOfNatNat (nat_lit 14930949307799331304024810192749754450630854013371481130520741485440977816001057730056204422173992959353168098810230336006654281185945384928054333133547034514018030967718652756575915231606480224468810543743310792695337911087404106421577019032566829981456315572446801055404719267782481742319051652070065187652242337588033397129912318938275660430429374370385608868404547668740458533098723834423463518395050032681318855474364411142538942504671841796111118746963872664198245347097955701648704464525878292434729848245305659167228624886451762125636171793802369248536662731064743445808019531340321210744204175263173900258541713497744012966590400978558969475612850922297227986795789423079873799811547896716346884506664501751404970514955024417888012644559975202588957282900844188711753942355881422653157509203394094974321171351764946351786209098429179827189056194135416356735160607445081416038079287196663228742741159198476865882697503375688843992517025310159140227413390667790200981672332709318414587500708660507811176154913491699386530991988816975972106269869724774922524925671302017994799377019463696741670655047125433569469638917279842394330577042682263717910453158847215914330843833147634552800416805410080682867541761400893633457665093927937900850724158868979360180184576333418960528007740666784397347328112528548877222330751327362397522320557300633247744564008442792389485136507134823676282709214914838300283549390573793024168384974492056000223677037632942810124403211442624893627070473256087574662946205006369651695446054391258599962989131994134808458970180096949629044716666144230794533005012226343965440308268151095979270115373994359065600774882016253938084387895839974089299032033078671595589513735494391921511199062661282889752432986924408898523576233982252848630125863203625725001935408637215843975647365321039975163493496905023555788761213610343251999435277628176894965886050079199012809139225288929290921862996233260792638757412960433179480115347050476458516823348485793391400172572136332882490511981104156214709346871797507414082926777998711921750954588376704426981111450862371714660334545571926460284119463194818423252377218736956913261222998482767132378125181314837145539674141514378398164375894175150298177492732511071903310631932267260312539784646216143175644338542690656074142892874289031964742110470796512465626746025300424919149620505918083853850815769833707738022158977826514319397360898743109912542910812772761980306310003389357885346925771025166897565873355912905365760719052903768145308605055471018859013875660980142881742228998305819123696204214281411217803502584026411623556329171899232042766356425790513030189726739985823602506851747043714422497678837024661168204025196090022364817137862394950220052233524478488787933887665259364265820541880370792855311160554242660857797164256873406518407266700768403922150761533146145291780830188861908675353622603041214824964217942872324365955475444945890819625991677577185883009978659731858109628703991854745606639712894134895241370375188570937314599119217556230336638367829268341971758975836307806208099267612006033337615673236810516541030584913295089557061873115946571240659428736932867274139279080124236938230521420650816218627413742010122586744720653990099489885959069806511773467371465184874678253076503136167546930183600435355897379823967120230976615441029328829272064233459657732479950042383479743517834279730166207943670089806586173462748863629212218546851031900825923746385216185800950325665294398269022070497690527866600258987402186026294668841334531290974777459085698748622624657647688987608617544326008594385354704064345211779412749802223284516770215539819729135381413808025421966670916574951277982492358213849491204066147964652839061555092731215679159053531359353098215788716008528546468088433839590578000891182928260528027594526802805522433)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece237_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece237_q852_oai
