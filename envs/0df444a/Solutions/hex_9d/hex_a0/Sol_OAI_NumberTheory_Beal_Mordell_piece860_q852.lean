-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece860_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:55:11.515469+00:00
-- url     : https://prove2.me/submissions/9a56a61a-f313-49a5-a316-a06d8d4e1fe8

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
private theorem piece860_q852_oai : Chunk 69541741064 69667445328 :=
  certify 0x1a486d071e9df30d360802f451e81ea7b235db71c029f56aef51c74da80fb6cae6065168f481c5031097e5d8348196a04000d4000400cb4cd3d2f4a891ef1409c7bf0bd646969414ee481d6ec73896065b889e51c03686a93895643f2798602ace8431ee71899370403ce084dad60cefec048e04000e400036886b82379114caadb13340076fe113e9d215a2abe481852fa52e9b5895c6fc0009af7244827ba21586008a075e53409fb3ef40765400ef7f2f9bba562802c5d49708ea7632efc06d3ba45bb160e89e562806e53a9bd5661781abc5020006a000110bde57367b7ee534d49202662dc402f38f29bf2c701a3f29c17c74e9afb8204000c40000e8c3b5b1cdbb784d1df240e77ed2c82d54110eb22808658313468682e6ec0c9021a6ed0adc28067ea88a06946222c185ec4ce01c7030f4517055574873df8045395404cbf43f44c10200059ffffca1fbf32336ca65bed8a066bd3788d84a80fa055cb031e541d73c04a117fd8a04000a3fffe80ad76c97451d5c81becb00e2c6b710ce5704ced6380301350cb5121e48fc272c0d78e256d7efc0f100e2815074e847b27625f6bc501aba569df5d62786582031098cb8d8a6f156bf01ac149a3a1eb9fb720186fe8b940cc92903040800127fffa0afe64dff26918a0c36480f72160a881c6b5bec100d42045f6c5bb5ec5b792013c5bc1de59442e4fb1402b2c5342d0c85939e98e01e3363ba7411bc5bdb140800107fff8f3e014001963118fe0814ff72c55b86954a41049004eac2f56eeaa26dbb63807d8bb80041ae8798c1b2c0eb87650fb1f5f2386d8e000834db366cd17974f1408000e7fff62a8ea1d0c56214db858e01c2f0165cec3252dbf00bc23069053123a44aa3810001afffe7fd0ef0a1a32aee0fb0c05d6903a47e2f1551cf8e01720973f7677e9c9ff140322e723fa9fbc1c1e8100018fffe297aad173788fdff38c49020002dfffbf993e3cf6275e971b539206fcf45d316d9e3b227140109c116833de28ff918e0400053fff6400063ffff40015c000fa44c4cce550add3a6e8cb00a93e8b95122552858201adb6d420e70fe4761e734039e9814be88bacb31d596028302000b200076000b20006ca48f62d560b5f9d26180597f02d64a008b9269d2c03b3f39d20da4b40b8ae9601176f87d8757ea630d4cb02e79680f421c8621dde3805250fa884b4c502f0f1c03c99d9148ddd309e762800d60f5750f09c6b1771c08002c800198002b800170ee7491e9bfaa719fc3960466be836d4ec7541bc3008d20714d0d639e2ad8a0197196690926d52c203240082e989cc870ca744e281da741a0c2953cc12fc04afbd06d05e491cde801cf6210b056afc8bd01f9bb7e3dad03d7b782040014c000ac00144000934454a13bc6d2a089dc700f3293a6ff49ef37e6c2580d7df45d4f8e79d9edd1c002b1e025ba1b7eeead8e016f6cf6ea64f9e1deb1408002680020800168000d8000f8000c8001380011 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 69541741064) (instOfNatNat (nat_lit 69541741064))) (@OfNat.ofNat Nat (nat_lit 69667445328) (instOfNatNat (nat_lit 69667445328))) (@OfNat.ofNat Nat (nat_lit 4412415046940523352043551825379054751260060192588112624309259750838018616110144040859977132518836797590003054288356944727337054104841456122808451478290956881775911400809936505407702047828169112659944212738960124300025258670629597028092705080617888174635096581945462685078106828361083661855116215142280747336876673101666949570119622469482190107302347508225938594711612817373601613983449276634304273575877942531892605259537638480056437740517486277372078667618866567296641306966168985283201077304239159387613193021767546102622215444634471899006978767937359217006305070196002197116533293280890438532577534899335064179117452046869560785578350785865536981047825948394770020330037020783757228509344538642086661954670323831542814826051574128558351251451258096002541879658434511132973838412189215539129720687303271424695171703523238374798241839436645078739440094070865644079731290295286549645251148580698827123022495890091109522987708164679671733623044874316085126074208337903436503438489591833920369178327934985568719923133394343423168475414521062716308714948368103303227228881595184055526541937226397242931742198276364681652766241304024728252311809098148648461592577227539530911909738618553274736957635687518803775351583953559302737124055947149811561429968867781456890809040521250414460075669715645435658381685945911190982546839250422537683582238934003056768913447485306634403622219257789460902937531925183940459930412968024573170922591519729168792808650590602234675664359208462614253753946495789510995422981777628114974557514547405249829257170117754776247480667407710803485734831866252030057781459181229359950856791564960898520805003215064952964087779447903869977467281102190249849899566152986218304642532969742099188048697621854856138041279415652406896540312553536689069628986815123882776263052833793306457583001676616456736882026649309036697220487233557587589772936477949317882948351408415278441159698048739180385870328179728563306686656721897918295656512088067352751226030453237165704318020619692019112676855155942639018799751393985465976441252486695578182175701755352505096244655496239176235050503977269212090327452417242656313790711838061584286436403250255260025035610255678241589015960340229787095987921779674564529054951643008413133090434308943641375863735743709583388861821187499661864404393297239487565433098450910719048903710919184560512206879488780292650432606013769051090714175287608959501338869954623963381691636322628169761657925067880426606506615589360204076374020005344526654810078945117924725992634115445628755339623978341706676829897253105969345864391614917260703432721) (instOfNatNat (nat_lit 4412415046940523352043551825379054751260060192588112624309259750838018616110144040859977132518836797590003054288356944727337054104841456122808451478290956881775911400809936505407702047828169112659944212738960124300025258670629597028092705080617888174635096581945462685078106828361083661855116215142280747336876673101666949570119622469482190107302347508225938594711612817373601613983449276634304273575877942531892605259537638480056437740517486277372078667618866567296641306966168985283201077304239159387613193021767546102622215444634471899006978767937359217006305070196002197116533293280890438532577534899335064179117452046869560785578350785865536981047825948394770020330037020783757228509344538642086661954670323831542814826051574128558351251451258096002541879658434511132973838412189215539129720687303271424695171703523238374798241839436645078739440094070865644079731290295286549645251148580698827123022495890091109522987708164679671733623044874316085126074208337903436503438489591833920369178327934985568719923133394343423168475414521062716308714948368103303227228881595184055526541937226397242931742198276364681652766241304024728252311809098148648461592577227539530911909738618553274736957635687518803775351583953559302737124055947149811561429968867781456890809040521250414460075669715645435658381685945911190982546839250422537683582238934003056768913447485306634403622219257789460902937531925183940459930412968024573170922591519729168792808650590602234675664359208462614253753946495789510995422981777628114974557514547405249829257170117754776247480667407710803485734831866252030057781459181229359950856791564960898520805003215064952964087779447903869977467281102190249849899566152986218304642532969742099188048697621854856138041279415652406896540312553536689069628986815123882776263052833793306457583001676616456736882026649309036697220487233557587589772936477949317882948351408415278441159698048739180385870328179728563306686656721897918295656512088067352751226030453237165704318020619692019112676855155942639018799751393985465976441252486695578182175701755352505096244655496239176235050503977269212090327452417242656313790711838061584286436403250255260025035610255678241589015960340229787095987921779674564529054951643008413133090434308943641375863735743709583388861821187499661864404393297239487565433098450910719048903710919184560512206879488780292650432606013769051090714175287608959501338869954623963381691636322628169761657925067880426606506615589360204076374020005344526654810078945117924725992634115445628755339623978341706676829897253105969345864391614917260703432721)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece860_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece860_q852_oai
