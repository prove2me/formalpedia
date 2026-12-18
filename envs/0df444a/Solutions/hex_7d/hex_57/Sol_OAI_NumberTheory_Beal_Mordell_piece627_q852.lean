-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece627_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:59.248995+00:00
-- url     : https://prove2.me/submissions/f2d5f575-6327-4865-b62a-db9a9c0d3596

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
private theorem piece627_q852_oai : Chunk 33988156484 34069543289 :=
  certify 0xd931569c36be1a5a1992401ba000162c3541b62a281df5d0c28ba72cc8790c0537743206707368e3860734f81d7c3278da0f40e39f5b220048b47d83e480d72d0c3bdc2b5c409992c0800158000bbe6fd65feec339c3232481cc35419a9e1df4d410c0ef0b9d3ec0cbb770c564810007100025b58698b855b252fdec49020d60fbc8c81cba5d6181812cde993310b0cdf24903506d8e02e55ef7065192044524722ee2baf6cb012408003b80018f14cad61ab86c706e5e481b27710ce6e0257200bf2c08003e8001e1ff21f91f4b62e830c096054c9d5652c65708e7647020010600093d0819439efe5f60c1e3814dfa5bd89d5959791192c08004480029c457805ffa6701fc288e04002440017400264001a3fff83fff3c000440003c000440003c000440003c0003c000340003c000340003c00034000340002c0003400029171ea3ce79b69910632401319a5df0916b7cb05a4810001b0000be7855633d46936c0431c0018dcd06ee511d461439601e9be427820624380b1404d14855dc473541ce0e48100033000093f37e3ae7c2b59436972c0e70111e43906cce47fe481e0d9aca5aa2fab4d331c011366ce7b1e9c25e88e4801d0eaae31114b7e2dcc90056043e409ba31b85f803102c6c0546fb4604c5038f381d6a2a198ae78592061faac7c25299ac4b3d2408001f800043b565b518589f7f3c4396066af04832c38e8119cc700717804cdee7991b819eb54a0e22ccf1e9cac900f59ce95048dd9114e638193e4446e917fb1b630c02d951f93b337295eea8e024d34475ddd9acdc671408002380004263a48cdb0bf385b66281aaa24911a6fe101b36c90304de520b25cbb5003d920059aca8d6007800864f24049a65b039ca1ca38518e0615abedd3414206b88b2401818a7009bac1b3fa18e033f1f4e13d2c5a6967c7011e184e47fc5ab7a4ce3806fbe8fe2e0937dc47c503cad3151687b8871f18a0708e8b73e0938257f040d0145509645256ca0e28076fb99c6aacbafb6fc032b787a30d3ca846b860518c8a8040e66d80bf0350f71473c27e8459e1810004b0000702eee47599745e6162c90153bd75a3f7a584018592014c5e5bac4c7f4cb1632405135627674216f3b6081030968b4cb3d1747f0c0cd9a93d748db66d56860400144000184ad42e7862eb6dd010cb034d5905a4755f47f31de580d7435eb77f33f101cc503b3a542822d86b35698a0000669ed4007bc8556c700741ed494a1353fb6b1920436e8acaa60c35aa9bc700ea155e51a8c605be15920066ea737b310f07f0314024170c66b5c2f4202b8e019c76b394209e00e7ac701757655b6366456e5f805ac7c85ec1f88d5bd00fad465ded36330f38201ffccbe15163a3a94b140ca2c8aa3f6c7bd3be080492e148712d50643410271edaedf75efbf9df81eccabeae13ed2162fc0800298000309f0a3b925340443f2e4806d82f624512e1e09f45009a0dbbc871528a9de18179a542acc34dbfa770c03471a054a29f4c097e01bdd1ec48ff83bcd70401d901bd08afc103da0804fa833351d5517d1cffcd021e49c2a5e10051132181a1006b2631996834fc08002b80002d269efdbcf1f2ec298606e066105f87f8f0fc5c702c66ff18c966883262b920595193278fd1a374b4c702983df422eb0161c0ce38048a9a38c7190d6fa971c08002b80023800198000780003800008000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 33988156484) (instOfNatNat (nat_lit 33988156484))) (@OfNat.ofNat Nat (nat_lit 34069543289) (instOfNatNat (nat_lit 34069543289))) (@OfNat.ofNat Nat (nat_lit 658328776110606531360644025766816494304401919011342575283948493186253772265743395446818364662205762648082103314841585761815464576364540242293180564435607667752619334738307820350152070725340651864657951166605581376166349850361650200357687671211993258146163029000807950286123561442184657506690768540368615637898566964143321421826846275853643436999327389814592145577084346665245575071532280067778508399156766341616370362908580069168367474475287288068647685502883893359945138262251591081527538995756717375115180943810885809935426387896245525246460838847665405101750454597549738562872328669990129675156319019422291209398056971096070620794435993255269422498056345528372955450771559092050078805069149891313758177621990089265504457751648469806513718936965894453521839481710250375125458599302102987677359184200725287575840422281412598383706112357447918996123933143923515644291463975634399454525476073266233459154649912433403330750314247525322730029218125427706426688024033136019334395432555950237452196798998305853257008483511958330807076140807591949060780830158043780945527329591850845848340063617026187582274777724853681139194759608612425018813223698783715480253224392307741751174102026834269062213353043300402722383052117711135257573494825547016064010356563328847061596503677890227819001593902461938231282557999694957618332536067882790152408762650097796355937822681106088858314292413837963533922476135578354490943848944643071654493564718522990851531961867746848339585596830592954913233981611277626464829347488807957975712030955656388348088366496973832774737856870719672281120836318903214463500555266796301673374863118542849452881306412451095763096835609326382438325093939845495629271198387386372808405610172429269533105790144399628030216822536387145186591147003896444368451313904587731706431794119425406734309223329705284148768278993783035761621555057481209264715575173605949806059908751140399519128603893599737706961570376504394994953144872327185122607941839887739996124503078600728066078012309936960894560444721566046787035131739095644641676525684692416667590634699079357567198390514727508530821125413547828778675418239038771539747570680321023984019466445928729064185369347834238916991721192871509210196701210443537671536757045414334732882236291456619116425415738361191922755758534988040496187710587378753501496791028848342757442798934854085669757521761279743868015423255027545979956586124112780032861038988508572921370161608625114354202609621626478373692262336731721953650596611760124999150771574439988893794327218532495324448075614068391620470549797757898793589466891975857042096519056776809431192873638506495745830333726860295594522880746526088623422176444943987444171935749481913243610261356359211671921977706422285870034472966468827915367389715476812470536352590319876720114164786310370743671935879742306241700045741322095447656380102352705176545433339885724918642590965010607686318079882377025959798011310863986668335102992048290322053606857506824) (instOfNatNat (nat_lit 658328776110606531360644025766816494304401919011342575283948493186253772265743395446818364662205762648082103314841585761815464576364540242293180564435607667752619334738307820350152070725340651864657951166605581376166349850361650200357687671211993258146163029000807950286123561442184657506690768540368615637898566964143321421826846275853643436999327389814592145577084346665245575071532280067778508399156766341616370362908580069168367474475287288068647685502883893359945138262251591081527538995756717375115180943810885809935426387896245525246460838847665405101750454597549738562872328669990129675156319019422291209398056971096070620794435993255269422498056345528372955450771559092050078805069149891313758177621990089265504457751648469806513718936965894453521839481710250375125458599302102987677359184200725287575840422281412598383706112357447918996123933143923515644291463975634399454525476073266233459154649912433403330750314247525322730029218125427706426688024033136019334395432555950237452196798998305853257008483511958330807076140807591949060780830158043780945527329591850845848340063617026187582274777724853681139194759608612425018813223698783715480253224392307741751174102026834269062213353043300402722383052117711135257573494825547016064010356563328847061596503677890227819001593902461938231282557999694957618332536067882790152408762650097796355937822681106088858314292413837963533922476135578354490943848944643071654493564718522990851531961867746848339585596830592954913233981611277626464829347488807957975712030955656388348088366496973832774737856870719672281120836318903214463500555266796301673374863118542849452881306412451095763096835609326382438325093939845495629271198387386372808405610172429269533105790144399628030216822536387145186591147003896444368451313904587731706431794119425406734309223329705284148768278993783035761621555057481209264715575173605949806059908751140399519128603893599737706961570376504394994953144872327185122607941839887739996124503078600728066078012309936960894560444721566046787035131739095644641676525684692416667590634699079357567198390514727508530821125413547828778675418239038771539747570680321023984019466445928729064185369347834238916991721192871509210196701210443537671536757045414334732882236291456619116425415738361191922755758534988040496187710587378753501496791028848342757442798934854085669757521761279743868015423255027545979956586124112780032861038988508572921370161608625114354202609621626478373692262336731721953650596611760124999150771574439988893794327218532495324448075614068391620470549797757898793589466891975857042096519056776809431192873638506495745830333726860295594522880746526088623422176444943987444171935749481913243610261356359211671921977706422285870034472966468827915367389715476812470536352590319876720114164786310370743671935879742306241700045741322095447656380102352705176545433339885724918642590965010607686318079882377025959798011310863986668335102992048290322053606857506824)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece627_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece627_q852_oai
