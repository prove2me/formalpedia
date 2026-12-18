-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece682_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:51.519269+00:00
-- url     : https://prove2.me/submissions/674a1747-dbf5-43e7-aa15-5c7febde2a9b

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
private theorem piece682_q852_oai : Chunk 38590043764 38620146448 :=
  certify 0xc0483e1ea5b78ff2cfc70218174c95dd27520058a01a1fe273158ba6e795140c6be52244350844de8193f4afdc2a42cab05cf2c056e743d9d06c12317e01de1e5946bf26264e54701a9f957bcf8aad5f7a008e9340f12a9a8e16f1401e098b82a12e72f61cbbd17b607551b08c6f46b3f80025800058002b800033d78d2f0bcc95fd4a256681f3d75eb5ad4f19fefc0227ad299d14d421018e481094508bb1431e54bd031b98ba360215418c61802c71e752ba8eb674974cd0042571e04b053c9662e3814d7e5dad2004c322fc05b18943f15ca71d01ae4801d235eaaa31df5145c5008b04005905fbc501f8a02d9f21a0d6ecac400d32458d53a98dabc1e4802788f64154f99f3d70c03c1ae3cf98527841a89960611e111d80b7b37c30408002980001800277ffff0ce244a55d9a91e84d79602c6577e6e35dbc64d70cb03762e1593a20e8f94099203300200b5ee3feeb30b240076da7afb49ac17f758e00db87c44b12592bf72c700e810a3c6862b262c9e380777ad31ea445a062c51c0c67079b0d587bf6fa860029f5667e7eaba337c300f031dce54b94bc8d2180323aa32e4ef3c17fa31c02e2b5ac4a84fd6a420803dcf7156d03357d74b72c03471917431a392677e025218f893f0b4a195dc700ade7923b88b74967363804bb71ef324e0342ec0d6ac7bd25b35636e786060449e6922410b050b1400b066355e6e0d47069b96077df2363f1ac763050400ac41eda08b9e730ad2e5a601c3c4899b792dc36f8ceda6bb293dc5340cea5802daddf522534fb31c100e19ffc5b07d9ff545b9202015e4108b06a4fef4026c4c45ef355ce15787968801a180e91fa07acb9800257fffd800237fffbadfd9eab4667008860806b488e47e7ec416262c900c040682313bf4a7ad8a07243d4b61de04fa2f4031b875897ae08679e081f895e9d2c96a5beec0d6a9384c59171606a2d960444978fabffe9e2e40800217fff98001f7fff79f532aba8229225c6ab960162a52cae9caebeee6b2403b1b1e0a02b0be158628045e1f5b1528f5379c8c90303e9d81d2592ac8de1805ce2521654a635b4fc061c3a604aa352d9d398e04000f3fffa4000e3fff9210e1be57aa4321bddb2403539b1d376333026cf6481971c3efd127a08889df2c03e273fafe14ad4c50d8e00b8b715a542df62fdc300668451f986fc21b7d63803a0bfa632bc0f55db0c0d2e8d03882c7ef86386062d9d337d9d2d86acc303378efdace10b4a758201935dfa84630de735c4b3408001b7ffff800077fffb80008800068000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 38590043764) (instOfNatNat (nat_lit 38590043764))) (@OfNat.ofNat Nat (nat_lit 38620146448) (instOfNatNat (nat_lit 38620146448))) (@OfNat.ofNat Nat (nat_lit 527699790488268676602375514560708821800967474076554258513904342461261812110896615561661811328774918092638038604863440995500953184817254536807706867905738715234810793636655597537311737369903511880414169811909138267106137870191134386885850397239375883312018055325317167192838299298983894943705988581010955976044147559194467929814225541972211079503058115537445894606994828473804978732046046791797521615913688362419795045558187844151377171095779261168034548143595521527228086275616616943138990058126272027564252553192705502153724017853339079054649827781764685014266294146176416392886886949250841528942306618852706547570091382042073761440422794909545232538821259785366959566839713241377486485633687494946152350129190999487365665644884783665607128278841916248624851344176497755642259950018706581846734126282922235731217037494310541132574481740790859795812181430291626435753098912889410858622374931492162222672347061298361483866319005015545573825371934742080071072136146889067542777433598060261008999859002500578587435733198215520129153756121228656522094121884920921641145485153735669803460999435832399707266356959273661239216960346451248050033231200877819970613945019253995426456918940484761905876020607442959642547243787101975939208374921247627084934647658886570214152527191403775358117100737353094298085545651929238899547842390396841862167699815237289073834531152285532799844630705822268554998094694138122731381930929635184583097119418729146140719547852722916176023078254242074963122334636422140607937023238040580937538017564091482148914884008957069028657867632797966323448923614799640861470929732683444419352165665861728117549771855265978680952113290498795188108372028072090455754027312169440962490955052017094775235814092702377629859477842381899434863596859036571876274917056283782987727508430639896121042653525310609608467831156338565062461584688730454220364703403890295409407409364812061068175592482821285492541919106065343586995710636370913807589022980625914862057636727091151740910885849877653282631418880494340707793102291289954929840104134332988426163272962017871167466498425427648728112116173853324472367127800287498213091247561345716478736170633721247124247728188726466475411659685560123061476803852874307988334784793266095652873) (instOfNatNat (nat_lit 527699790488268676602375514560708821800967474076554258513904342461261812110896615561661811328774918092638038604863440995500953184817254536807706867905738715234810793636655597537311737369903511880414169811909138267106137870191134386885850397239375883312018055325317167192838299298983894943705988581010955976044147559194467929814225541972211079503058115537445894606994828473804978732046046791797521615913688362419795045558187844151377171095779261168034548143595521527228086275616616943138990058126272027564252553192705502153724017853339079054649827781764685014266294146176416392886886949250841528942306618852706547570091382042073761440422794909545232538821259785366959566839713241377486485633687494946152350129190999487365665644884783665607128278841916248624851344176497755642259950018706581846734126282922235731217037494310541132574481740790859795812181430291626435753098912889410858622374931492162222672347061298361483866319005015545573825371934742080071072136146889067542777433598060261008999859002500578587435733198215520129153756121228656522094121884920921641145485153735669803460999435832399707266356959273661239216960346451248050033231200877819970613945019253995426456918940484761905876020607442959642547243787101975939208374921247627084934647658886570214152527191403775358117100737353094298085545651929238899547842390396841862167699815237289073834531152285532799844630705822268554998094694138122731381930929635184583097119418729146140719547852722916176023078254242074963122334636422140607937023238040580937538017564091482148914884008957069028657867632797966323448923614799640861470929732683444419352165665861728117549771855265978680952113290498795188108372028072090455754027312169440962490955052017094775235814092702377629859477842381899434863596859036571876274917056283782987727508430639896121042653525310609608467831156338565062461584688730454220364703403890295409407409364812061068175592482821285492541919106065343586995710636370913807589022980625914862057636727091151740910885849877653282631418880494340707793102291289954929840104134332988426163272962017871167466498425427648728112116173853324472367127800287498213091247561345716478736170633721247124247728188726466475411659685560123061476803852874307988334784793266095652873)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece682_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece682_q852_oai
