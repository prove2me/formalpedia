-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece137_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:26.84034+00:00
-- url     : https://prove2.me/submissions/bbd02dfd-a7cc-4612-93a5-eaa539bf72d5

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
private theorem piece137_q852_oai : Chunk 3810438528 3810732552 :=
  certify 0xc45ca38086d9ef55adc702bb46d2c6ba267d9f88a58056b09eb51bc3edb9015f3365d53749ab256c920468b0e7f3b08cc2e40b20c39237f73ed42ece480fbe603c0fa3d0d4bfec90355001078ff2bcd9d81eb8d6ac756f4fbb1f0c08a2e5f3845c265dce08181d7783e79f898cfd912c0608622342c20adac012481bbbd25fedbcb9bf120f2c0a491d047b85916de7e072e2b5064fcc25bfebb240ed004eff0f841921e8118ded37eb7ab7bda3f8cd025ccaf766967e39ba67567818563a26fbde1d158fc0ac20c3339f2d57e54f8a680b0ce623e4d93bbfbd024882094346caf525210e7814e8753afabe84de33f9cd02a06cd805190736ef8205555d95974aa600f9040eeabdfdcf9b4333f7e0302bdebf4f2c24ddbf02feadbf779cb3bfa68202c1b34e8f71f92db50408007e7ffff6ee889e43fcb0128535a6814a463f9e4b79c361043cd0152ea4f6b59a40c7ad22581849e27daa13dd9a6a51c08e83b3ba76a27919cc69605043cd182f9499b66e8cb0353a41b36bea998e226380f2bfcc02cc6c2c9f1dd2c08c763e87b511944e7e01b824c3a5ab4e82b87470258430b3a11816e0f659204af44505a653b21f48524080fd7b09b9881784fa28133d7290330de607c2d1c097447d87f289af99a08166e7715570ba8b42f0c0c90a212790649dba608161b86497cbeac9732f5cd00e9a7ea6d71773d021e9201f3e4e929d341e413f0271d9fb4b6fb560e8da38141bc79c5f0ba81434103651bfb0f1cdf4396c565813bc3f69956d41dcfa68cd02a17fcbafb514c9599e92057a19df3e7cc9dff8074b00f0ced9372fd86f5d814104d1826d89cbe2bdc902778f862e804486f7a044f54a32bde18359d43026dbdff6fb91e9589f8150a7624f9806f258fb1c0aed35d67e92811427e05da499e455584c40a0ed60c7b2d9b3cae25aa8815de18ac6f5c3265750c0705dbb48983221404ade8aa8109d1baf82e739f38f545f4113cca77a48c58a05fadce5cbbc3635cb4302b745ed996df5288d1a79a042d4f3a161b9bfec3040a2197987e34a3575a081512845659e2c66d94102f2df6262fd19d07368a07713c975aa0624d40b629b85b89efb52944ac9e059d517c2af0378746314072131759656401716d08ee6c807aefb6e8ef1170dbe7018a14ccb926409ca419e046b2a0ec9c1e0c34ab7aba355bd00e5b9192e88135a56adf83c01b2f4102c240d3c71ff9af4d3203a9b0270a7548c10f8c49a73a3ceae063fa6ad9eae96c3ba6e1470b5b229b70a08e04f5a6cafcb5d4857b092225db50328ee95dd4ba8659344df6b590028c09b6f9857acbc65640acf01b87614bb839e7dbd9317776049e67fe51c0b95209419693af367e0548986539f0f27616f417b575b517d3ea67a0768e0851d58db31f99f00f4e78d312bf55c0c6f3b2f72a55265de67a6a39dfef213b713cb02610db6c1432439958205c244cf72b47ab5b047cb01afd6795b53da710682013ed5dd0dcb11195465240b339ed9fe66d590a286051063cf3ed7cbcf1d040aeb64725970a431046281a7cd3c25a307ecc0801af800a37ffed7ffea800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3810438528) (instOfNatNat (nat_lit 3810438528))) (@OfNat.ofNat Nat (nat_lit 3810732552) (instOfNatNat (nat_lit 3810732552))) (@OfNat.ofNat Nat (nat_lit 1726544683987702929249710178446946179307900860944381597860629449883040496646834973392282401417782584331124204790515338056752298299634335060958507484223556937452143440481964580327884119786066910289086375746951124963872006863388716057980010467665638349216963585340764425332792936003482166542264677550798330006518567533689230728850190562452611337774107596072878884336793625676244845846317856123369277289028450071119380446651959406905606873688855936697436391342669561729772322325552975751345392580728969486563810145271095061328231478140639484331270030086330272051868203567346371399853832744440026158771582650451595780909759405878767860391061530232862737002327062650220566528198552126195929713949710107548429141038128793246131541034791246680756602737170503853231496624064461651052404847913154506456417131447399936599599005713596360861015084703622516179158833061265666877301615604663814238434106394394084523289160159093690047772139750574172997116415012721174824072402131185370321126399990274351301405713744610665547638987962525598825499526162872414110693390952175911840877462046698037511152942769750684248236937654536345696877361785086533305354598922059694055756298730863304640517066066796475558592045941330598232390895737854544585209547757630862808328848065552878463818070628063425644117383227444221800215022732022261493550652342634005214812070384120950399993042737670070277428073799825450843596959083557367312277620687582895053697864479191328567942900967270609782105278271780138535616288255626796575192843248840834431735464063057145623371019818368185143501290318598009333380514711547387822542472063636810485559297071904166727522287379278530447443422351525041819363255870521368848008427555668484333075266462058016784659680340565672214676811650680132464069181509226053539633364995913712874103414227330450291470182647739530942811713583389805753275794688504505452762728324126474206493907437434394182758238543141280357183792436812350289784901405769671278193707067897621246767781641943159741604405919080559777126610027757537658579584436414202767053674514365088768338821058241187354684201148564160803092663472414608208587037658278247364063870581746918390356663361459220112881654273181901570473606546647270937478847163422202570604143804156012393605364452737773454618956584099323152420545873003151196121607195831444209188164584774805404801148790662389884296503822810474822701071505716733718461338974432311413044754236634291839238304276153030964180480058918387410850329409462140467981257171117900555653298486177921702298219485176454366623692367333066342335511106313526137338558556680817078287807163440986998628106116787817272142479095012541801335858888840321613919069348892512494970753412352646137438760547535099036728987006695047110799653471780864) (instOfNatNat (nat_lit 1726544683987702929249710178446946179307900860944381597860629449883040496646834973392282401417782584331124204790515338056752298299634335060958507484223556937452143440481964580327884119786066910289086375746951124963872006863388716057980010467665638349216963585340764425332792936003482166542264677550798330006518567533689230728850190562452611337774107596072878884336793625676244845846317856123369277289028450071119380446651959406905606873688855936697436391342669561729772322325552975751345392580728969486563810145271095061328231478140639484331270030086330272051868203567346371399853832744440026158771582650451595780909759405878767860391061530232862737002327062650220566528198552126195929713949710107548429141038128793246131541034791246680756602737170503853231496624064461651052404847913154506456417131447399936599599005713596360861015084703622516179158833061265666877301615604663814238434106394394084523289160159093690047772139750574172997116415012721174824072402131185370321126399990274351301405713744610665547638987962525598825499526162872414110693390952175911840877462046698037511152942769750684248236937654536345696877361785086533305354598922059694055756298730863304640517066066796475558592045941330598232390895737854544585209547757630862808328848065552878463818070628063425644117383227444221800215022732022261493550652342634005214812070384120950399993042737670070277428073799825450843596959083557367312277620687582895053697864479191328567942900967270609782105278271780138535616288255626796575192843248840834431735464063057145623371019818368185143501290318598009333380514711547387822542472063636810485559297071904166727522287379278530447443422351525041819363255870521368848008427555668484333075266462058016784659680340565672214676811650680132464069181509226053539633364995913712874103414227330450291470182647739530942811713583389805753275794688504505452762728324126474206493907437434394182758238543141280357183792436812350289784901405769671278193707067897621246767781641943159741604405919080559777126610027757537658579584436414202767053674514365088768338821058241187354684201148564160803092663472414608208587037658278247364063870581746918390356663361459220112881654273181901570473606546647270937478847163422202570604143804156012393605364452737773454618956584099323152420545873003151196121607195831444209188164584774805404801148790662389884296503822810474822701071505716733718461338974432311413044754236634291839238304276153030964180480058918387410850329409462140467981257171117900555653298486177921702298219485176454366623692367333066342335511106313526137338558556680817078287807163440986998628106116787817272142479095012541801335858888840321613919069348892512494970753412352646137438760547535099036728987006695047110799653471780864)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece137_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece137_q852_oai
