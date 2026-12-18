-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece326_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:39.449111+00:00
-- url     : https://prove2.me/submissions/c259b5df-4d9f-458d-a5aa-a84003cc546b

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
private theorem piece326_q852_oai : Chunk 11431265928 11437687488 :=
  certify 0x7bc7f4e7e684866d5f818086e4eee9324c01f0c0b8861ffcf546ec19da281a6ae0c8654bc1a5854503e201fdcca4bc271678a0719b0edd2ed6b0f8c3c703818115ccda02f9a84e4f534900a2d0edbd6c05a73b0e380ff35518eeb53cf7a70c070171fb926ce95dfebc9606cf73d117edaac07fcb240bc2aa7fc0f87f4ef8e69604005f4004438edf09fbf7361b45f04b021596fa50f119299e669205182a43acc7bf8aa8dc702e6c8a95b3bc82e048205e9e39b80c4975a09d4701ed7b0cbf54e45572066193d922ace040f34300925ca93e60ac91e5f81001c1001296ebc74056c52131a2af2c0302a629355d2d6ade819ea05aa415a31d9b3f1c0c17205125c73c14078605671bf464e222f51083240cbbf9b44f1966a8e562818b1cb377f9ca998ffb1c0e6200b37216cdfa97e0693858bf37e36f02cc302981b0ce3ef8dd092f638147ad4903f2d7b677d45030044958d7c61142ecd920575b0c7e0127f832208cb02c0a0574886b65858aa6b9714095a9362a4933d14aed2e68125b35a248d9ed33608f2c0ba9928394b464a0af46e681001d10013f4f845a755b74616e30c06640814f84fbd9957f648011cda4ef0d34e350331f0a5a1e9b0c3c9fe38126a2edc304b8a9fbd024deaa8a9b8295bbba181a0ae0d877d12995fcf1c0ac0b3fd64df9a5f88d2480ce4436a9da2ebb950ec902003c2002aa511d62dd2add2ea76d6581943630d11a2b35ada7c902c905a4d4933027696181bc34616f5b33c453d71c094de78e7944547a57e0487db095f6b32baa3f028afd841a691ea3dd816b24db5c275a49a0ac502dce71948c03ee3aeb8a05f039e3f6e871c34c24702f088151bf2db55297192046284b00be75c84e239240b02813e1a4233d6c4a916931c071528555de35d7128f6481001f10016b9856c274d6263cf95c50276b9c83342ce662118a049b4859dfc974b4c6347025f4235ba673cbb35c63815158b910c72cab025532c0eb1398363e4a1a95a8a48100201001818cb82d73ca3633e230c0c17622f1cc915dab1ce481ae0d7820bf23f32cf0c0830fca4ddb4df763278e05ea8c52dfbc37d01cc302cfccb3d9ddd770bce1818e797976373df96bfc5033d3494033f30a0ba22e58107f38d4bdb838692f7c902ed89e6fdb7299a28d919a01254ef8596ed81d99f14080109800cb602a9230a86bf5747d8e06e9bb95c299ca22f234703322c1f43ef01118c1e3815f2d899498c766542dc9012fae09eae2c428b5f80a6eb61d8767c6b77b0c080112800e47ffe17ffd880002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11431265928) (instOfNatNat (nat_lit 11431265928))) (@OfNat.ofNat Nat (nat_lit 11437687488) (instOfNatNat (nat_lit 11437687488))) (@OfNat.ofNat Nat (nat_lit 356206653680697672894224831196675220108097000342681754503634272931029091003321895832307425883676939928766301960416471834804347060345308593368309542150395236487612543779509086338560673375929676476763646479067808074864802302260241732096941450448222689525658076811315379837533193025443819491368600209987063718534943677181792324285229949397593834404065922970861309220667175146852161831276331791232782011642557402135611000499112337753382367548232117567387406158965736629163785656639505639005390822249054186968408839521290711231420291079760165134294644443739097933806571702824754480128878855222039915882706047971724837780313006341976975153273469132813455180008708101462993470028792562848334072774797932113734254443161385210489289449075519896378361264882847441800527642262510552350659245184049975557109756675991727554769244359395286353787034107670959120900801717683691017114979227442538883756561034921600970128041987527415892700838756473055274009286380358852622003878032716699652239548810072966696312679996271908849926065762172797803589923454153839580467926590454175548902846963382800516007634966010329859696084515486216275842356918792226852309345117957131184525758975003088051961220088564151641144632257890534309389999052582847225527176603121204738923971878103136443137496691178764532015385899922248038260354489640788341239698143246042483510085693103839565186986639160741809847140162190371821408952746482059306031860407627407847809703513522191578354872843645476150376446282797871276427215231638093903804758464025131301325723283953913473255726752148644290568069471380135195056361851066179457050041414477667305596412304603537380832082075154465785796265194532141197328931003324137120797696512819060877622520712456152844774714584137068058949337459001669989810974862311777790739485748651873931975383822536672207116708605520002846384369546027251736316231585674237358447468703050618861364088690972433779037255059516908889175127077088433634901583761745758527563266354999697526633524453771637203457701988106244545917811979708221749354912398683576962530869215161971894552681090465925521966792358444719526335437001593619122277487760620171672932333564968961859488919842269523579341859972605016389320326417546257593281225276650193100259213726639212553654763522) (instOfNatNat (nat_lit 356206653680697672894224831196675220108097000342681754503634272931029091003321895832307425883676939928766301960416471834804347060345308593368309542150395236487612543779509086338560673375929676476763646479067808074864802302260241732096941450448222689525658076811315379837533193025443819491368600209987063718534943677181792324285229949397593834404065922970861309220667175146852161831276331791232782011642557402135611000499112337753382367548232117567387406158965736629163785656639505639005390822249054186968408839521290711231420291079760165134294644443739097933806571702824754480128878855222039915882706047971724837780313006341976975153273469132813455180008708101462993470028792562848334072774797932113734254443161385210489289449075519896378361264882847441800527642262510552350659245184049975557109756675991727554769244359395286353787034107670959120900801717683691017114979227442538883756561034921600970128041987527415892700838756473055274009286380358852622003878032716699652239548810072966696312679996271908849926065762172797803589923454153839580467926590454175548902846963382800516007634966010329859696084515486216275842356918792226852309345117957131184525758975003088051961220088564151641144632257890534309389999052582847225527176603121204738923971878103136443137496691178764532015385899922248038260354489640788341239698143246042483510085693103839565186986639160741809847140162190371821408952746482059306031860407627407847809703513522191578354872843645476150376446282797871276427215231638093903804758464025131301325723283953913473255726752148644290568069471380135195056361851066179457050041414477667305596412304603537380832082075154465785796265194532141197328931003324137120797696512819060877622520712456152844774714584137068058949337459001669989810974862311777790739485748651873931975383822536672207116708605520002846384369546027251736316231585674237358447468703050618861364088690972433779037255059516908889175127077088433634901583761745758527563266354999697526633524453771637203457701988106244545917811979708221749354912398683576962530869215161971894552681090465925521966792358444719526335437001593619122277487760620171672932333564968961859488919842269523579341859972605016389320326417546257593281225276650193100259213726639212553654763522)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece326_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece326_q852_oai
