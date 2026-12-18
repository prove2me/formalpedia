-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece702_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:49:40.389681+00:00
-- url     : https://prove2.me/submissions/0fd5f428-1648-4aea-879e-3338a56e17f9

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
private theorem piece702_q852_oai : Chunk 41918575460 42006434976 :=
  certify 0x1d445a91f860bf3d37c7e6810002d0000f0004b00016fffe2fffdd0002d0002b0002b0002900029000270002700025000250002384072edd41e3b3afb8b2c04300ea3aba8ea78bb7f9604000dc00086754c6277a2ff6160114b020008a0003cc9647ed96974198e21804894274932bdfba0951c0800258000e50601932e0c3690c7d908a73340908b461834103b7a6a2806a0db843b76f60ca26c90395ed5176cf6178eb5a3804a51b0b15151cc59bb49001b50f46ae921c983a23800023e2f12d2d823b351c03d3d9fd1f14a2ed00a64801e0516ac601ede37c51c0800278000d37d3235e177a0d28e58e040014c00066c88a667ac1b8dce0547036cbfd5e9194ed20069920690382147ae28b01ad140233a980b16bf1f1b8e8e046a8428e789a12c204301f41c5a43754ce3e7820400154000508df2fcca42621ae0c7cb014552fc3a7f40eab5f80c52c5dc5416dc846fc0d13b1b869f52132ca0816200808a0bb477b9032c35b2c5a918439a2719a04001540004c3a9be9b549020131c30240e217d687f2620667082389ac55999fd54b02000aa00023054f68349498d1148a25803852e4f77f53d4275c500092212b785d66a116181eee3896e30fcc678fc02d7ab1e9a2f254dc81000550000f8c97b665ac98d9f8cd34d016b0d50da1b33ebd90aa581b908aec7cc9e07b9831c00bf5a87c12f3fed46e8e079c7ed17dc1fa91853c703348b29ebe33b87de8201ee914f9eddfd806343014180a0c005a95e542517672a9ae96019ebc801edbb737cf407bad01d66ba1c837607d0dd0a7937fea4e40800298000634423f9fdab44b68286040014c000296d5c4bbd1fce6585040895f038f366684cf0ee481ce3309efb291158d57c903542a7e3b5fe3656ffa3818b6cf9832091bb03e51c069389cd27d6103a078602b036d8e6abd6786b040a4f0722e16c959e76028300e8a170e27c35601f200a78059676ff0ec0d2f2bb825dc7dd000eda85e57f7d569fc0014400021e43e0f1cff402b4d0d2401d65989c89d117cfea996061c62e0dd0bd0ddfd914037b2c8583b44db1c810004f00007e1b96a5bc4e19b1fd0c0c5fa6e82aec3958f5264804eef8a828eff986e49d2c09ba54c76d07486c5a0810004d00005b8288ccc463dffc44ac903dca6b7ad9727e19768a07de933944b5623c6d040800258000f800168000180006800038000c8000a (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 41918575460) (instOfNatNat (nat_lit 41918575460))) (@OfNat.ofNat Nat (nat_lit 42006434976) (instOfNatNat (nat_lit 42006434976))) (@OfNat.ofNat Nat (nat_lit 100505139654574441145239677648631946830976604826649950519804124517566587906465992199653511639522593142425029582592269781020275646301499992201451365464207035570701619752969856562347972107718862738412544309179613832573338038385298901885394773507057718768264728429955513334106826540718390144081183308454603472756128817721937924986516217240563292146848918052804989721352888637129694694367978039894483183644804178983456124565277963522604645841178179363693013701323400394663229275967989621070134274685100366068215526354753391841181114723363073537331553085371076835793307747856262183032079917883142745441340125005115810138834974123515000739866802034917223181070251966620312284507842637368840397025907821163991846268700474746592090197003016061812086391490114589933076199358374174352118602206824749705877609521839716123054478058041118277683794349263098602870274860761787876772669278785652850354193076928439570863352336108036292655996213769331928513625949868617152795637088742473992935849085428033237080575232602233153607972473010857968437221923723762665072624213660362299796103556223070402088265824139837377201438791310677760064664544706408544364225245512701826070389396743489813185383937126580791222158510878960970710038904166641033131392333385316275639983568780203116376642980799964305609402025465473621963531594184826449559127209567286400046736486152725562455080811417678723482946589341097928439269142539287741470704851507713692331310206244731813954484382613670767560112130633389999257536311327163708841280006210212918338147090808055780121269534901377047730598379390208263288476802340701261246839883909306922816907921050635263739731708407793094872980016707849432858655868752487004742007941594931765312347747405175468661149598024680633525815306274538374088777042915455980687919559270714187186914424962603666399998453734585233214813305069469500283376762201295791771862814142645338941427409728637323064754950413563158881599660249363896124698113035588720459437017079090133521978535025411635462168422860869833966984601474689443788812858210197736526409387477164990636629079263328313875921677048086538) (instOfNatNat (nat_lit 100505139654574441145239677648631946830976604826649950519804124517566587906465992199653511639522593142425029582592269781020275646301499992201451365464207035570701619752969856562347972107718862738412544309179613832573338038385298901885394773507057718768264728429955513334106826540718390144081183308454603472756128817721937924986516217240563292146848918052804989721352888637129694694367978039894483183644804178983456124565277963522604645841178179363693013701323400394663229275967989621070134274685100366068215526354753391841181114723363073537331553085371076835793307747856262183032079917883142745441340125005115810138834974123515000739866802034917223181070251966620312284507842637368840397025907821163991846268700474746592090197003016061812086391490114589933076199358374174352118602206824749705877609521839716123054478058041118277683794349263098602870274860761787876772669278785652850354193076928439570863352336108036292655996213769331928513625949868617152795637088742473992935849085428033237080575232602233153607972473010857968437221923723762665072624213660362299796103556223070402088265824139837377201438791310677760064664544706408544364225245512701826070389396743489813185383937126580791222158510878960970710038904166641033131392333385316275639983568780203116376642980799964305609402025465473621963531594184826449559127209567286400046736486152725562455080811417678723482946589341097928439269142539287741470704851507713692331310206244731813954484382613670767560112130633389999257536311327163708841280006210212918338147090808055780121269534901377047730598379390208263288476802340701261246839883909306922816907921050635263739731708407793094872980016707849432858655868752487004742007941594931765312347747405175468661149598024680633525815306274538374088777042915455980687919559270714187186914424962603666399998453734585233214813305069469500283376762201295791771862814142645338941427409728637323064754950413563158881599660249363896124698113035588720459437017079090133521978535025411635462168422860869833966984601474689443788812858210197736526409387477164990636629079263328313875921677048086538)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece702_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece702_q852_oai
