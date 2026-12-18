-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece562_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:55.315657+00:00
-- url     : https://prove2.me/submissions/454720bb-6106-4dfa-bcc4-dd98e53bd4de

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
private theorem piece562_q852_oai : Chunk 26757836901 26772450004 :=
  certify 0x3000110000984dbf8faca5484a42ef2c033db22aca6ecedb74e281416591ee334cd36ef31c00c2f6894a891f113be28072438caa96620993c10067a9a31e6332fb3df806f5f49e055663d8a3c500a948a0e4f7980e2313142ead8001de8f790ddd00dbfda533d81fc77547acf8e00c1dc9bacfc461c3d8a6d9d700b72103688263d9770007500005c20f0390b3f64dfb0bc900f6030d63dc024228e8a065877538aa6770f5224700f649c489d11817c656e581b7a615be8be4294ec033f32c953df93b330f8e00df2cd567cb75c3f327bcf54078dfe338865835a76263d749a7fc00ba24f2d74c0024695ab4df95dac001cc0000e24224f1bb9e5bbeab2cb02381a9dd572a173b5db9201a25067173a326a966c7011f989e26bea718ba61806524241c4ab2a6296c5034ec8d2e9ea0b4207a070d071d75fd8cc8f1047019af0de3d9a7cc797a000ec53299827703380edadf6402250aabb00e3de1c7fd437e7ad9f7d93aed31c03e94219c9a87a317a080999626d98a952879c100a3fef6b8ac7f19a44d34e981fcc9b5921571fb4f6000e200000b5a79c54e0c75208c392019578073de415e8b5d1402fa0238a2bc52e4e858e00977fec3a61cafe34c303f4c4641067a63f2ae638134978ec3516144e9cf1c035f8b03a7095e008b628054d1b81dcd67c54a3c50245efd50fb6df2228e181a1771181a66390a0c100f60e996e61d95cc082030301aacb6bebbc3a3db80684590ba926c6a4994071796c0e394631d5942165f9698de06551522968114058cd4304da2005e97e00ee85a30afaafda86666b4402494922e6d9cd872500c2407b8651046f0c039a956974d4cd5d7601741f132d4e25ec28a1b74403184d787fcb5d86e32405c52a3bec86930c01b2656c52ee69260b5d97a607da1162c14aa2b2f8991ed91a189425b93d6581a38ee6ca069ae800367fffe0983811feee69f1b5e6480d023659afe3bcfec42d4d000425fd7388552d7e6180601aba9e8962aad78ac90376361e2199e3969d4001abfffefb3d050009816ed602c700346fc213a92ca2d08e92062cf8b4b5adc5829f9acb00a6d5b98d01f1e3ad6ee581d40525fc4b7b33c5ec5028bc846d447b92f2298a013e17b85271353650c301ed6df11ce2e38d1e6180494c57e6a281bfcb30c0ae97dd1cca2b3bb4a0816449cb07faa23106fc033cceeabe27698431022680100ffdc3fbf37e145dc9001112fd08d65491b9623819b18acd79651d2b9002f46128557f958aebeda1aa0719c39425ebc262e3e3d68072282d401a18836680c58cedd9e3d26a62c1035d6456134bdf6200a5713977e5983b8331240e7db70834beb63c27e03030327cab817db58169d834436df3cc81bc4fbc7033d140496e6b3325b82006846e018f01e56350c702971dfd6f33759af8c69e6fd583303b45140da0d3e9c390747bde807587be769834e70265c9026e710964d0d56300068ffff92865a691f41de1cf9e32c08003380025800057fffc80004800028000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26757836901) (instOfNatNat (nat_lit 26757836901))) (@OfNat.ofNat Nat (nat_lit 26772450004) (instOfNatNat (nat_lit 26772450004))) (@OfNat.ofNat Nat (nat_lit 43873861606954475982924992923779421151797080820342781362715493219803431181931678803173187823501644460439577370646000935076645758506842333620432985352500758661891018599554031102697139771586953646678466964907581264009949663326002770750452231676135764422083404926783955243827994517723760287058734868225745623452837276972463529981523906170722143653597364661928560201985294492967677738263125858032815351511090161883993413250226343845138604197612987210675652992125864862185158862485901972269148695260861565439506847704201972959513308341882586036569010047982468917512841341114053559431789707326536672439330822524433352949735663301131305608043649888955015400794196605058249984069020069557973470862952535412526491256600811654761954721297442603137450619394865071667089685491303595454021321366239730583139944391250103605367509368485692983604567565067128658731019555961431964538705557286883197483236077900723906420205929853240107445151663189440758416828976708655604015331804549287273895254015238053828715242999419438150887387959008393865110412491000290858334216420086051240209733852926009425448387870140356917132676321516128231445494874087553764097881731774655184890970165748425691092436124233075167509975960758284078972279536098812451297007900692577516382509028864885507763170296342744937402036917444082179425268251501766865862594458646078983929426671754237689730756789649798231672302078504397891052473802113622845314148170738025560509233826044513999947269215684524979762299579431322424199841660280659747027199083434191617907801617947534333990548969769521536595273897525733310684177339532777270139267575355620207924646795550866392469401515549907308405801857446611573991359408175734714694739646277735754050210426617371796950102861283537491022402928109393535387890057503216113838720111619042227347972909024135386329425341426733354540562588308858473185241134709497768430521752425499904774717634944876375439200336465452285294299881204593978862149982763962134831964671504422272594126687275078797682222834192191576643555137760863431757025731940332967081558322517180486681287086378291615608515413059148334882123420846270935679787249779903752199119783370038982889137458271123364928610194040309682682909090838152757140863885198309454909033446669483364173971998327412962555360130656451936605992467175776041393302029479744261300330136208191294214475677536458022498176182020515028155866372541251515292148087965969486320022784607130341160107389866461233118408666578859813973150281480687187235214245113652201980036608831044246181497335487928821925887113931563594703646080394473752600839917642521936225033796671813762793113073904762350962110627846) (instOfNatNat (nat_lit 43873861606954475982924992923779421151797080820342781362715493219803431181931678803173187823501644460439577370646000935076645758506842333620432985352500758661891018599554031102697139771586953646678466964907581264009949663326002770750452231676135764422083404926783955243827994517723760287058734868225745623452837276972463529981523906170722143653597364661928560201985294492967677738263125858032815351511090161883993413250226343845138604197612987210675652992125864862185158862485901972269148695260861565439506847704201972959513308341882586036569010047982468917512841341114053559431789707326536672439330822524433352949735663301131305608043649888955015400794196605058249984069020069557973470862952535412526491256600811654761954721297442603137450619394865071667089685491303595454021321366239730583139944391250103605367509368485692983604567565067128658731019555961431964538705557286883197483236077900723906420205929853240107445151663189440758416828976708655604015331804549287273895254015238053828715242999419438150887387959008393865110412491000290858334216420086051240209733852926009425448387870140356917132676321516128231445494874087553764097881731774655184890970165748425691092436124233075167509975960758284078972279536098812451297007900692577516382509028864885507763170296342744937402036917444082179425268251501766865862594458646078983929426671754237689730756789649798231672302078504397891052473802113622845314148170738025560509233826044513999947269215684524979762299579431322424199841660280659747027199083434191617907801617947534333990548969769521536595273897525733310684177339532777270139267575355620207924646795550866392469401515549907308405801857446611573991359408175734714694739646277735754050210426617371796950102861283537491022402928109393535387890057503216113838720111619042227347972909024135386329425341426733354540562588308858473185241134709497768430521752425499904774717634944876375439200336465452285294299881204593978862149982763962134831964671504422272594126687275078797682222834192191576643555137760863431757025731940332967081558322517180486681287086378291615608515413059148334882123420846270935679787249779903752199119783370038982889137458271123364928610194040309682682909090838152757140863885198309454909033446669483364173971998327412962555360130656451936605992467175776041393302029479744261300330136208191294214475677536458022498176182020515028155866372541251515292148087965969486320022784607130341160107389866461233118408666578859813973150281480687187235214245113652201980036608831044246181497335487928821925887113931563594703646080394473752600839917642521936225033796671813762793113073904762350962110627846)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece562_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece562_q852_oai
