-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece768_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:52:05.83314+00:00
-- url     : https://prove2.me/submissions/d96679b6-82bd-45a0-9f19-44b454987337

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
private theorem piece768_q852_oai : Chunk 52575205768 52666078436 :=
  certify 0x114159219cc97e354962806ae2be0a10b8607b6172c0800177fffd800237fffdd638ab86eac49bc3a8a480596d339f559dbd1efd4902bcb559432812e11a4465807ff414115c64959d6614d025d00903e3cdc637df819a907e959c2cf5886fe4d03260864896182c5814d59a04bcb3a7dc2e29c6d2272408002580003800278000b7fff57fff0800007ffff800007ffff3812917e663e115dc44a681b37e79c358c4e14a4ff2c08000c7ffffac6781df64ce42880860612349dd9805aeb7024975096574517ca5259201286a97cbc5598e693470200045ffffd6e2972275b28e26f28a581d9295db5e3f48833d02a10260a17eab4fc1bc9200bbb4ddfeb9c308e843031bc473d85a3de194ca3804a69a3e16a9c709d751c005af2390887ff8aeb1a48018ae80b01533d6cfdbc9035a5fab11989270c621818a285e998df2cc3f2c502d84df123a9eaa12a4e380b36e9ced9bf9e8f24101ea2bfe7f9e9d9fe28202c0aec9b486cbdc6b3140800147ffff7064730eca8f8dd22e19604000b3ffff9bb1dc8b1b6ae0087b01340358424a56a5e06340b9a68054116b814e6908d8645039e441f1cf69b65c1f80160d3f455cb3f0cf410112a5ac08e5b3b5b7263818825f4a0805292b6fc0c4a53ff870a95b8fcc8e04000c3ffff9551150eff6fc670d614b038b170befe3576032089201e48c303c094a31372b2402826fcd78b654f7460807782a9d0c0c9ec884b1c0e83b5703d5ef2055786004d825549806df3a3040800197ffff8001a7ffff0a226a4e44c689dad62819479ae9ff10a0f3fc772c0f6905c429c399804f860745724a950a4d14bb0005f0537871cbe4e5f8100036ffffe0b34f4df1b54c5c4b549010ccddfe6798534f7d892063947ee9d422df7fedd240b289e9b5dae85e5ea080df174283134a5748fc0c03dfabca6e39911386042e234e6711b6d8604300c968426fa4dffc3828a002911b5f05f3a2208c3007379c13c928a957f820163faa12c22328d33040fbdf1af78833da09d224819b7a1f241a40e5c3d00faec7ad029768c57a04000dbffffea0917112172f44e3f140eb1bf04a93e3ecbd586069e43fdfb602ed0d59ecb0200071ffffdaccb2da69d0e6f29f807e0ffd7650e38f3efc0b909947c2c07c86e6ca4818fbc52462f9ca423d00173e1b338d4aa68508a04308ced4f4963b993f0179f8b42322189e8582073826c9b004bf1acf04029831c9ec2bb2d2b28604000e3ffffd1377d6b5f925e602ed4b006cad36e6d6d2fa02b7a58038cfa76d1a0a1eb98ec903b783d7cc930e7967820149779e45342d009c11408001c800108001080001800027ffff8000f8000d (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 52575205768) (instOfNatNat (nat_lit 52575205768))) (@OfNat.ofNat Nat (nat_lit 52666078436) (instOfNatNat (nat_lit 52666078436))) (@OfNat.ofNat Nat (nat_lit 91995862566850906900408348325166763035863169534840888465281996283373711142148569291254064498707437126942521980184269492427750267125039863336817302250179056676936257478255700157829882061708680236949501468613126724413980317630886915718571569000418588713447204425231836311691844041765552884849176929691444455638195732594620942733155444950002410316559682358591570847710851256279700200204180350134206709657293628151507710952039397369713099521385526777771088605192160852478311093593214834204230560182431500796512052105563344233937402058526097180675725749270708354532557869382746643102217556610971680702052277006347984358912747841324453873945212423692359296396079025240891199376624511217818007540047266201052181530077959367101942697412974002479746640361182811580916726854712247851674652663988081934874853408842578870182615379028685066271868295673033254876068281329992516117641900783808817438415760051326350167078922260860765708789298422411689001698298473928718029980584916338493645236005346563427150602856092032844616137557115181378358603409549233965103957994875453940879434421861088765211448306347269714743177417470626808161188120643084826108085123240071087136547086928726338293032642299169503423564712429663163509357141686870012623698882464840551858466925950998463383945830096745739731513728059251569005654967889068957441466506965317039090769235199410772351271330091930269384718203864402620078260670202428468166121791216144203895707673601601792602748187632667104103269470241755619129149559486536939522877093798590899572752100554289498878294302017595496614539326411711061038355645717574006974184744364965658451074017678949084430343611943932661171020524193754803638783588048890332001525459597371402728677859293175408177075120092303490540433471731907236267849340910063382326886704265453300300514506492889972952542614193091158398501252107376057238752673953228635815091222113237332526245416954028587242189441658600556821057135484933280489799358652844751053249714876955191601579289356865401041210425597073813555865067832469735963708396506483060301999523003223274454809767372693157317702130307980705404777476404488444423301772066242963032591074463653503632317289400447196782347374053257458782154253773152084819418797617411312647407732464302305750503557140345287864061810793743375082765217941340773311565797192792153652949583134733) (instOfNatNat (nat_lit 91995862566850906900408348325166763035863169534840888465281996283373711142148569291254064498707437126942521980184269492427750267125039863336817302250179056676936257478255700157829882061708680236949501468613126724413980317630886915718571569000418588713447204425231836311691844041765552884849176929691444455638195732594620942733155444950002410316559682358591570847710851256279700200204180350134206709657293628151507710952039397369713099521385526777771088605192160852478311093593214834204230560182431500796512052105563344233937402058526097180675725749270708354532557869382746643102217556610971680702052277006347984358912747841324453873945212423692359296396079025240891199376624511217818007540047266201052181530077959367101942697412974002479746640361182811580916726854712247851674652663988081934874853408842578870182615379028685066271868295673033254876068281329992516117641900783808817438415760051326350167078922260860765708789298422411689001698298473928718029980584916338493645236005346563427150602856092032844616137557115181378358603409549233965103957994875453940879434421861088765211448306347269714743177417470626808161188120643084826108085123240071087136547086928726338293032642299169503423564712429663163509357141686870012623698882464840551858466925950998463383945830096745739731513728059251569005654967889068957441466506965317039090769235199410772351271330091930269384718203864402620078260670202428468166121791216144203895707673601601792602748187632667104103269470241755619129149559486536939522877093798590899572752100554289498878294302017595496614539326411711061038355645717574006974184744364965658451074017678949084430343611943932661171020524193754803638783588048890332001525459597371402728677859293175408177075120092303490540433471731907236267849340910063382326886704265453300300514506492889972952542614193091158398501252107376057238752673953228635815091222113237332526245416954028587242189441658600556821057135484933280489799358652844751053249714876955191601579289356865401041210425597073813555865067832469735963708396506483060301999523003223274454809767372693157317702130307980705404777476404488444423301772066242963032591074463653503632317289400447196782347374053257458782154253773152084819418797617411312647407732464302305750503557140345287864061810793743375082765217941340773311565797192792153652949583134733)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece768_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece768_q852_oai
