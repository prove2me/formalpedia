-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece238_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:15.760369+00:00
-- url     : https://prove2.me/submissions/d08d75c1-c543-4a89-9525-57d089eed600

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
private theorem piece238_q852_oai : Chunk 7564999536 7565635048 :=
  certify 0xc3c53099fc40756549c701dcafd31745bdd4e838a03aa5775051f0980b1c3012ad4efb25c210472045386290cfb04bc025f4b035c0f8e3c71f8f11827920290aff0383ec90e6f401e836da66521e3327e281a8b6acc2deb2d0a350c0ddfc1c74c2d2fdba9d3e68089833f9bf477847a772ced5c0c574422dba19b9a7d61665745ac068f666e72c0e9966c8b0124142c7e018cf50d1d0531801cbc701a092d06c26ebe767a035b08738d089152501bb340c738eeffee01169fe0804921e1b0bfff90c6a6613c0f9d679b7693d5da19bb9e930ae423fceb47015de205be86cc2077a02715731d56a0e74abab334400e6b0d9c2a61d877ab93d2caab0109f2431c09a05716c0bd65880871e5824e9ca5409650074c02f2948fac7f505a746306b30adc10ab8c39c903bf999dbc33d599b15f27545445461abfc5cf00edfa906ec03a5a518200c9489f2c7e631d7f3493403df4076e2db14761e7e7f302d8ab12054a68d5b3c0dde5aed911be18646d9ecb7c5d1e9e230ff2c03a9c5d00c1945c8658ab2209da8b503be28d67cf4100126ffffec9b442a3c6166e6f2632c0c48662d7bced260aca29603a36fbf7335c6f391c30177d9dd42c42f30c84419a033923195199851ea00b934066669cd15c345e705a2481c7c717ae37f27963e1490240590728b525fa6ca039a0478e23426f9bb26bdff9340b0f34f0c693bdef728604def8b25d6a0d124541240a6c466ef4fb22faf426481daaea0cb75e8e77083c903dcee2d42a90d8e49c8a0420ea97cdb8bac605a9d34089983040111085d25e466811b97634b5282dabd1b1c0a729f7d1dcd1f2ac94a4804c1b6dced63d3ca5ca490090b6d1a5f486cf39569206c5db77e9325e4c840f240c9aa9f4113b878b4c08e058426aa317a7edb832d24092494ff8663cc9ca60810174ce48388e2fb10f1c0c2c57f40dd0d18517fa480e44b4230721c88a0f11c0985f27230e1fd8f0ab64800c13b88ce25f670d031c0943f53a11ec7c34b048e04ece9c9c327e77ea343039e32b170d62c16139a380ea711595e2fabb5ffc500f82fbc84bbb8991be8a00fb41bcd79b264d5fa4700c73bc80276f51e7718a04a3c843ebfe58d1404302aec891bc68e71436a2380957ce61ec47f9f4bd024b66050ae33ef94a3a380c6653f75f071e608cc503124204d775470b27a181973d06636b0f8b3041008255b4e47bec22058206b6e6ea0750da9ab791408de8174bdbfb387c4c8e04b17e489bdf180b8943008100c340274a7ed06181f9e0f8fa7400231f70c07197c39cbd5d41f33a281b766bc5bd73bf34190c08a9d30dba082225c7e047b228d7bee6fdc84d140800c1800707ffff7fffc800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7564999536) (instOfNatNat (nat_lit 7564999536))) (@OfNat.ofNat Nat (nat_lit 7565635048) (instOfNatNat (nat_lit 7565635048))) (@OfNat.ofNat Nat (nat_lit 5958716413631901376750367023866207791815092628158163739724243373116058300058865272542427057696975407056008918137062478888545955678689002901506501989003017284267958195623050365495666159114605103250878654229053803469181034032102874842170823658534404488107667320113247440276237183013787687650107042989566464372603554467968603688626564836754162131075228359186184852044531673169076196817501592445829337406222811621887020627790174958086952840616478792358758145405290220296978489289232848108377281785228073676807316792530504450556938986440971790375584152629288591821641600285847510202393260116396474785902268729557183760031722975287556141676126538462233263294030444326517551505108440136646494106674906078690521315517764909345365960837613521183997932540279005243229274982742600216309571842115469522911706142028010306592715488751268964442890478177581264681673368307290398259234960113152813838385794018800777329338972737016641492763870896781557149561323346201858244031856087932537785469463010927767750693789404441968216702791890319328967045143820513910785000383637414407759636020913734866466220024511889711829847579670959828088841564481517258401222297005137040634681493101439501670620355705612894146369262599384823659273352759354656213359395423505312852063698043161101771923647113104845473326317937912810417845505745425467183787503688472389349434516211714831672699611103062089119163858109788132622886661417816062624418427020224513391330109601135001456467832163296682983373523502000049979533767966128437321231710507003703029424804344805062277536563508077217306545480794829998049703367934094518489305398061046936064103995151820304775205109347645633311539059630502466305129766714342758180025959785069648082503227091887721806939632883381958591345001325767265875452729858584681880230295496184248817468661767319662971094458540458727842100381571367815243106332162118632102692245210827120355782692166357027205233172899787003463349201624223205812187207194428856214777717324637538483844724447184376225199574471109644120027686431995475158908902732497208476884708169909927312780315218076276633022150875897325037658132564190671900024892779219919206408539778828397687898675083687172909934150074108910162132620991090385370690009293514348248664506391669747559637534453113423319322647428068381505373321853673522775495290307041520702346037776761659501986993967486063415964573054929983531122689) (instOfNatNat (nat_lit 5958716413631901376750367023866207791815092628158163739724243373116058300058865272542427057696975407056008918137062478888545955678689002901506501989003017284267958195623050365495666159114605103250878654229053803469181034032102874842170823658534404488107667320113247440276237183013787687650107042989566464372603554467968603688626564836754162131075228359186184852044531673169076196817501592445829337406222811621887020627790174958086952840616478792358758145405290220296978489289232848108377281785228073676807316792530504450556938986440971790375584152629288591821641600285847510202393260116396474785902268729557183760031722975287556141676126538462233263294030444326517551505108440136646494106674906078690521315517764909345365960837613521183997932540279005243229274982742600216309571842115469522911706142028010306592715488751268964442890478177581264681673368307290398259234960113152813838385794018800777329338972737016641492763870896781557149561323346201858244031856087932537785469463010927767750693789404441968216702791890319328967045143820513910785000383637414407759636020913734866466220024511889711829847579670959828088841564481517258401222297005137040634681493101439501670620355705612894146369262599384823659273352759354656213359395423505312852063698043161101771923647113104845473326317937912810417845505745425467183787503688472389349434516211714831672699611103062089119163858109788132622886661417816062624418427020224513391330109601135001456467832163296682983373523502000049979533767966128437321231710507003703029424804344805062277536563508077217306545480794829998049703367934094518489305398061046936064103995151820304775205109347645633311539059630502466305129766714342758180025959785069648082503227091887721806939632883381958591345001325767265875452729858584681880230295496184248817468661767319662971094458540458727842100381571367815243106332162118632102692245210827120355782692166357027205233172899787003463349201624223205812187207194428856214777717324637538483844724447184376225199574471109644120027686431995475158908902732497208476884708169909927312780315218076276633022150875897325037658132564190671900024892779219919206408539778828397687898675083687172909934150074108910162132620991090385370690009293514348248664506391669747559637534453113423319322647428068381505373321853673522775495290307041520702346037776761659501986993967486063415964573054929983531122689)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece238_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece238_q852_oai
