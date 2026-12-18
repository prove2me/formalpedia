-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece711_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:49:52.327933+00:00
-- url     : https://prove2.me/submissions/7e9f7566-66d3-46bf-9d5d-07458293cb46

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
private theorem piece711_q852_oai : Chunk 42514059696 42557056136 :=
  certify 0xc00174000f0edfc790ae9be37646524076f318d792f998b426796043bc6f731efd3b556ff240ec35637587c6ee67603c51d1c80e7239ea454703b86e7bb16f0f79de38a00310a0c786591395f040113f40876fa00e98da2808ff699ca60e1fb9b74502000e2000731e65f4ee36361a9c7da5817120d6ec488fcae511c900db65a7f107d5c001a1806d996e6d51290c867c500b1197f178aaf9ae6e18100071000345fb7cc50292beaca02d2c050604001c4000c02ce2c11778ebfd5a8ccb00b236fa8c61fa62044b3615d3214b2ac5c30207f78feb2a16130f8204001bc000b77864e7c1d45e9326d1240573ee56ebb0647e76000eb35909a79e41777c700da7478e8e6a1f0eefa3806679caa26b2c29127450144472188f4240730e1802522fa69b4a9b147d0c0b1edf34dbfd59a1c80ce1d22f38770e6c1410353f6bc16f8de6d957a92028302000d60004ce954395a7a0b9c1dab29a0168dd67da6e2311e4004b02000d200045c3cf54c7cdf7be058f6580758511a2d4f13c234b4900038322cde24454a6ce3807291a69d0c63f27aa31c0d23c44bcbfb6e0e7604ef7415fbe977c4cf403902e06b00d86db20f9668012f9fcab18a6ef0afc034f70601ca12a5dc806c83a8d9da8bd46accd2c0229c08db5c515a6dfc001940007f535cfd832bfbf51fb1403f26f98c62502628278e00e64439600677a57f04020410616e051c3494dd96011a1817c410eec32ae080c75b00413b27f9d84dfddd7f000630001bb619807ac4c15d300354d00e1f7c050d404bb972a3810005f000166341f5a5993a7382e3d2c0fcdebfb5a82a14c7b628114d7ac2868fbaad6cc501671379dde83798b7a004027dc98d52ba661c7d397640daee7ebac3aa61a7f00059000116a24562dc46a9871cb72c0e2e6cf60be50b90d55a4815da280eef1c2e95a291c05cdb893f8775a2227e0761ab358e004099832c7014b54e763ef6099eee8a00fad2b5b2cc1ee93b025e89f34f1d800b67a01d8d1b94450fed7d8dd2405ba700f7225bed676031d2daa991eb8d02ec300b62a2b7905580472539725ed80128f9493f51a4cb8f80b651f25ffed0089f80475c362ca5e1faf66d7cf55030cff76981fa4a69dc0015400030316b6dca3327da332d77440391ab3e56c3e27dc7d000510000941afff203e00cea5a5f2c00c270c39ed8cc58863e96011ef658a9707f04f3f00c41bed7c6d81c747219203d458ee43a317029b1140c2c7f4b1ceacb5a728606e9cd239f14aae74f400a32f437adad588004f74852e6b9d3ba145007b75df0041955c0f03c977b200650ac5a278d97ae3f800268000b800138000480009800078000c8000a (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 42514059696) (instOfNatNat (nat_lit 42514059696))) (@OfNat.ofNat Nat (nat_lit 42557056136) (instOfNatNat (nat_lit 42557056136))) (@OfNat.ofNat Nat (nat_lit 70346183708260259667979407757154801562284022904852868891155035624135744710639241257212990583865799863091296848092953704445499462586020662010820249739799226793358486261789017223681986543567754715711946720619789778544927323224609101438814670753659530049379247140914870127003862272840501418015547180110810882183954335923718421012331871436609366618001430216642348776704827793677841745728834186252620668362157951441725190260164753513489432531198646728069301016069375560155507987367156031065729325452117140955922259481581839507867936165375762366102430377047106486398255036717447180376772424572545309629873880433220875836944863112532729127803724339372371387010925164710402567647428046731015015767947336509195035171249664474062494193281191701470875331826017245673715654141554409369858510774523802373505032466000706529781076561414004397407693536313571204745378189159824951616084217380717645444147465139627200330077432561395048985012206447715337576969611885491345340142449558339860466922528649609110822043684461657228090329138291149734070967251886262955861597480994388844157351681406203419759686519236483209139769414099113419479486576294805730675630485156273453114189194511807493087582500392364828935056865155298675020035385928660140336038356856364209881665157866066818980763726102367415537487645301160701364694777951165387576689051178753297240119619036628464499912788196238547022924208094518212481413961548055222035071716861429141667675658714606304852021797507248989375144385461858039916798547709232618195600664788971888780778205459647883713810183288545173652044624604887180490900538455977840018404908419215109297536922643653184641077736079763165723012092370923464599613711670081529018824211819378274254752922478061826590122317078019465518184899558274788010498233758885690531819903474116082864611477309690814497340594825766506881037055120926616083841324138723101906921433107729552283904714755545378272820478436075015779238309144543266499561315578997253454406953334005961605135731261380818560750254955988543414046133561897216118735863097828246870843487914234446401613227892777831985453313634631851507326161139583515475490877912653944691829034004405422628154027173630378559569624865863969807028221472901471864223782344177114829523225804183551867003045422858939659668174341545188188813988308664384358715680169763269353907371658401474664726538) (instOfNatNat (nat_lit 70346183708260259667979407757154801562284022904852868891155035624135744710639241257212990583865799863091296848092953704445499462586020662010820249739799226793358486261789017223681986543567754715711946720619789778544927323224609101438814670753659530049379247140914870127003862272840501418015547180110810882183954335923718421012331871436609366618001430216642348776704827793677841745728834186252620668362157951441725190260164753513489432531198646728069301016069375560155507987367156031065729325452117140955922259481581839507867936165375762366102430377047106486398255036717447180376772424572545309629873880433220875836944863112532729127803724339372371387010925164710402567647428046731015015767947336509195035171249664474062494193281191701470875331826017245673715654141554409369858510774523802373505032466000706529781076561414004397407693536313571204745378189159824951616084217380717645444147465139627200330077432561395048985012206447715337576969611885491345340142449558339860466922528649609110822043684461657228090329138291149734070967251886262955861597480994388844157351681406203419759686519236483209139769414099113419479486576294805730675630485156273453114189194511807493087582500392364828935056865155298675020035385928660140336038356856364209881665157866066818980763726102367415537487645301160701364694777951165387576689051178753297240119619036628464499912788196238547022924208094518212481413961548055222035071716861429141667675658714606304852021797507248989375144385461858039916798547709232618195600664788971888780778205459647883713810183288545173652044624604887180490900538455977840018404908419215109297536922643653184641077736079763165723012092370923464599613711670081529018824211819378274254752922478061826590122317078019465518184899558274788010498233758885690531819903474116082864611477309690814497340594825766506881037055120926616083841324138723101906921433107729552283904714755545378272820478436075015779238309144543266499561315578997253454406953334005961605135731261380818560750254955988543414046133561897216118735863097828246870843487914234446401613227892777831985453313634631851507326161139583515475490877912653944691829034004405422628154027173630378559569624865863969807028221472901471864223782344177114829523225804183551867003045422858939659668174341545188188813988308664384358715680169763269353907371658401474664726538)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece711_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece711_q852_oai
