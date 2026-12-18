-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece294_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:28.149993+00:00
-- url     : https://prove2.me/submissions/a615409b-d341-4cf5-8ddf-566c4b129b81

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
private theorem piece294_q852_oai : Chunk 7717648704 7717651512 :=
  certify 0xb97725f7b870ca42ab140d7aa3ec77dcb831c7e0211e1ee46b32a3d8e084b03ad3fb13b71d599e2d82a4d3ead090da24701a73ab8f8f070ac720257839738b0e072e17b27b7640312c02e5373cef6dd92cb3b2f72ee94d487e4cf00c42151ccb5364873a02757e879ac830c07a26500f56aec105e80699555fcd76c90d83ceda5501a620667a366e369c9e7b3354939ee56e1bad3407e365e241385598f40782b8cd5f52d7b140ec3f0d65984d208760231c20211c352cd0454700797c864f8498fcd9b4c062daafaa0c30366c938d20d9426a009122563cfb5d6e9e0c700e0ae809b34555c72e3a300d89195a2d0c011e3ee227bde4b96d5168ea81262ceffbd3195138fcbae992c5d65c65f5b992030601f441f9aab4df5fd1246ddfba5be242781ebd8bd7ab78915d8fc0093a392d0d6be8442fdf23db6013fd9bdc9dfd96d3e21cf6e1eac64f2ddcb8e02d2f06cae6aa2bd27197e2fe04bf7ec6a96038aa454b5ce4e20ee74700234ce6ff331656b7a0187139ce8fca28253483f354038f5f7e487ce7b6dd04b952670f383e16671402c0323c0a4a25d91b6e355cf2c775231c30121b9753509354904a29dbdc8a8e22f412c0077bde29a3b0130da08066fda34888ee528acae8fac5d03efa1f9db8d2a9571f0162e849d90f34ba35809b5406441bbebc2dbf65c11a5f2c6eda0dbbd7ac700afc944469fb5979cf53a8b71052c5c8430043e9dd871154062154bcd85715f66692c09214df1fddebba849b8e00971ec6f7a8e6ade134981d701e7a52a356d8c6171e10ac159304d913a61f02cf00ce98233510a6196a58611a69f3b7b9abd51c0d5e2a90b10522c9a42b5249a6ad8a1c903004a107f0d72572d61807e39410204e2d0e371c73c05f472a9d208f5da6e4b1f719a419e104741535101346b6ed59df5991fac7c665c3fbe81f0405d2e7811d0466aee3148eaa137448c502c7289556a0a32501f801e53f9a861796f782cc33c0ce0cd6516789465a910d2ed046742b5ed3d240155fcafd50b5580a493a57d9d61bd63f00882889e39296ae4ec46421596947f8cf027843db4995996054619204068fc6cebb6209ef403d89640e21258ec7a7ab17fb60668458a049c0cdee3a3fe5dd209e6027344f1f9e06e49e0486182b2f1bfbeffb2c0c301de80833b9531de9aa4c2801b656426a02427a77d230fe15011f39e0324f9b80776602cb8fd2409e65b045fe2f047e60806cb52c8677d447f3d004dbcbf94b232fcc57f79a0b20119e704cf68806ee3d171351986d5259bf81dc5ea8188df79c06b3fc34dc71bc2cf4968b4ebe0b02e980357835b03adacd0e9c80688561512a2daa58062a3dd52c328b059ef1f293a20235d81c537452012498cd3589413e2d69f583d60db200b3de3e52744046baf0cb4cd80d4109e8329ecd762bb6a8f40dd5db00c0983d6fb93c99744f80dd987b8e1a2f193a3f7dac6279a023e623f089ba3e7d60713400f1a3ae3cccf77a59b8e0582ef7b3f0f5bd6570402b1c63fed5d53c6b7e007e466fc3c9be12e4032ced6ad327590d8536cfbae00a89f9cdc6d69136e4f37156aa05a6ba4cb59a8aa01f597d578687db2d0dcd7ba646553f93eec8e69803ccfe526695accccf7e8312abe96874e8a00ff5757af4eaab019a2ee181188c1f4c992002ae18dc3092a11982819dfd7aa7a08605fd1efa4c8240e0dadf8c14f83746c6e1be3be01cc29c2a8a78d6b6ff1ef003f39095d9dbe6022c2804ee3505300e614e15453c6b5b681ef9f59870627cb69617743379b1a580000893a6a0af8491328ba83014180a0c05060283014180a0c05060283014180a0bc5060282d54180a0a6cc45f7185bc35b4a4d57fa60068559fb038f3a6857853402ec9d337150712dfbe996030a2c4815c5bc02c48c700ac31adcfac10f9b805618d6e7d6087cdc00e58ef2ee11d158b763d362b60158635b9f5821f36f029c82b5a3d47c4b3457969805618d6e7d6087cdb72b0e7f61058cf6f7f417fa602a8e524b98faaec8ad6171cb799d763ce7b9a01d98619f14c42eb8c25d37be60f5cba2820104b0cfd1126a0c25d37be60f5cba2820629aafca1a29890ecf5fa08e380698369eaed8008869a84b8afb3b8eff1d424b4f407f22510573a4eac92d31b15c022e09f89c6d1aa5c6a0f10f189c74fb3d165b0927cca81763a98034ba367c19a8bb008b2472cc0f7dcd67f3b3ae630f14035c8e2d4f34d4a9c48e5074f5923073c4b510e065805f852861f98abaf0ce8cca34a71238f8001d80002800038000180002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7717648704) (instOfNatNat (nat_lit 7717648704))) (@OfNat.ofNat Nat (nat_lit 7717651512) (instOfNatNat (nat_lit 7717651512))) (@OfNat.ofNat Nat (nat_lit 24783692613631322655249079403188040475495532429124108581274808380003199226054592910234565195681112018804948072244788580868279844911484879615990141206717065340118508449047341239644298117857945063579148108748941839795936424987807318904802204266278264941289362140698613407038761004505209082150997898989353788881355612517705262382748686193408863502949218573686514497452305553283380908080838810791287646431183590332813285901917589250311829591852335219499264027328843191844484718800220710772882415758156479150139834143838687340116431664497786123099694923783062423701177877897280958819393589090513246119976395461095297017935193692542947420845271943215831238241062289455948245668971775104575832256348759992008699953178025518242908958363494507753212492927374356952672822895856188405160041365417593178802445908510075346734920220049054646502912669216656196278885594620097222940854145072090896716061705976522933363856862713249653328316302825000232232292562456102597242949033875547955991952386307045541828505301143186631632089800788684913466465017126635493090893747443057637483001542449191803144458855690703041722568294176453830820849918639374335844595223214948632307958218042037556987114685176401632450282522106826490404162021815150067332037306931745742744133422990762854020220495998590632560004973205928927085477783334475082203392253027697756925584082767400707115484464526971239613136937203721058669898089873592928899593007927060454842198667454569506167116825050559537633125807111035569082593472115322597126467386072118506505836575969524442916252150507661137504358751631853101884239028310799762303493749931295183602804240827769193638097319065835435161719234498217381783456172632696105747745578896029264350740705863090310521977528829329015471608484287842564570435981898368628273406463605198504823954046075905837557357530710979125929956621314246047308117770372085569429838411374810647319336419763296016579221971083678227020058177976407412030044869620930391414447018068362791946304178740405049075972237804423343635196515003580163849586564333984715732176075062001692485586343929544736404209648096879197407014009423242537196900698375600644271659107667645054420966427824083174119296107139910145802312554945537092015688683914117421412756131198069528586507090917278691819250895443639199135477365918560883891683082464946324886156042672458274508576305723629806250777052766206387154894076322599453574208466523129290602229832817615953806345446957147009485470888218377989777347372778313604095535849938142876898449479121865920539769816568747845663039537913588265266920895170779482395872061657697366562043721365841054583928476145971803247577694824436124253768433590729112728291596787931575262301656211576630345050399473073698840582284945042259084199734109945918634816978072189435053687991578184798226383587694782366237389680332564785298705576191783594680861833935763886036278359928166598461367761666101930884736145692296672634901012828160811680914276649491876695273422578743026692169532227006746172829397352325690529163166757021109748427819444991471270330550805855032726262604047512656890478675387065577345683271402455444388409012618441317024632816639192486305671160060462396698143504134299868373847049299468789225974138223964114176609191254762657059969824493390019143361032598648158665409850686083267554201718608345759237687405924550040675484164827667562243573495835265945068449035388824358240476207760625656434570247989076722031843495950561819996714020182702820677354548792506019134233689928649499938523392230313791313713046950097334027763544357551148941257330211845567572964415140494506628836307065392352427717154046644383716284866349142146702028715083535576062109903611923388520509687806871086778618241720151466523277050733053760501850793123138133120516344200729149793327185527562998763605988882758872985902251537857091036248760438794799781666109811058986374724262234081696168459912602430005144290187762025451696153668795777299917422090912801545461272543760476266972528269328385) (instOfNatNat (nat_lit 24783692613631322655249079403188040475495532429124108581274808380003199226054592910234565195681112018804948072244788580868279844911484879615990141206717065340118508449047341239644298117857945063579148108748941839795936424987807318904802204266278264941289362140698613407038761004505209082150997898989353788881355612517705262382748686193408863502949218573686514497452305553283380908080838810791287646431183590332813285901917589250311829591852335219499264027328843191844484718800220710772882415758156479150139834143838687340116431664497786123099694923783062423701177877897280958819393589090513246119976395461095297017935193692542947420845271943215831238241062289455948245668971775104575832256348759992008699953178025518242908958363494507753212492927374356952672822895856188405160041365417593178802445908510075346734920220049054646502912669216656196278885594620097222940854145072090896716061705976522933363856862713249653328316302825000232232292562456102597242949033875547955991952386307045541828505301143186631632089800788684913466465017126635493090893747443057637483001542449191803144458855690703041722568294176453830820849918639374335844595223214948632307958218042037556987114685176401632450282522106826490404162021815150067332037306931745742744133422990762854020220495998590632560004973205928927085477783334475082203392253027697756925584082767400707115484464526971239613136937203721058669898089873592928899593007927060454842198667454569506167116825050559537633125807111035569082593472115322597126467386072118506505836575969524442916252150507661137504358751631853101884239028310799762303493749931295183602804240827769193638097319065835435161719234498217381783456172632696105747745578896029264350740705863090310521977528829329015471608484287842564570435981898368628273406463605198504823954046075905837557357530710979125929956621314246047308117770372085569429838411374810647319336419763296016579221971083678227020058177976407412030044869620930391414447018068362791946304178740405049075972237804423343635196515003580163849586564333984715732176075062001692485586343929544736404209648096879197407014009423242537196900698375600644271659107667645054420966427824083174119296107139910145802312554945537092015688683914117421412756131198069528586507090917278691819250895443639199135477365918560883891683082464946324886156042672458274508576305723629806250777052766206387154894076322599453574208466523129290602229832817615953806345446957147009485470888218377989777347372778313604095535849938142876898449479121865920539769816568747845663039537913588265266920895170779482395872061657697366562043721365841054583928476145971803247577694824436124253768433590729112728291596787931575262301656211576630345050399473073698840582284945042259084199734109945918634816978072189435053687991578184798226383587694782366237389680332564785298705576191783594680861833935763886036278359928166598461367761666101930884736145692296672634901012828160811680914276649491876695273422578743026692169532227006746172829397352325690529163166757021109748427819444991471270330550805855032726262604047512656890478675387065577345683271402455444388409012618441317024632816639192486305671160060462396698143504134299868373847049299468789225974138223964114176609191254762657059969824493390019143361032598648158665409850686083267554201718608345759237687405924550040675484164827667562243573495835265945068449035388824358240476207760625656434570247989076722031843495950561819996714020182702820677354548792506019134233689928649499938523392230313791313713046950097334027763544357551148941257330211845567572964415140494506628836307065392352427717154046644383716284866349142146702028715083535576062109903611923388520509687806871086778618241720151466523277050733053760501850793123138133120516344200729149793327185527562998763605988882758872985902251537857091036248760438794799781666109811058986374724262234081696168459912602430005144290187762025451696153668795777299917422090912801545461272543760476266972528269328385)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece294_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece294_q852_oai
