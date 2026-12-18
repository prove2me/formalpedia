-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece266_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:25.643836+00:00
-- url     : https://prove2.me/submissions/864063bb-73d6-467e-b08d-4426888bc711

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
private theorem piece266_q852_oai : Chunk 7685259612 7688888880 :=
  certify 0xde30c63478ef209590409b9f9338f0176791422812c95e17f7d998c84fc0a9bef2465301430f6e281490f4ab3613ca0edac502e1c268d1ddbbb4cea1816850291198b3533a1c068a19205d020b7def16257ebcc70395a180e2dfa355f7c8a05ba5423f1d870d5daa4702bb11d9d336caa338e0920548ce63c875b14b4fbecb00fc7cade19bbff06778a04d00d3d86b1d7f6bc0f240f710f066884dbaeb178e0348da3120c4b737afbc7028a6215821ca0c838dfc9a05f4b9d836e4b6275edf240868643138ec7c57f9fd96055156dc051d912fab48f340fb996df7e350b782db64805122c0e08272d2de6fc90305d8f43ee5fe68a83ab9a04e9330bf15be8ba05c1b3409372a4501c96061b66a4810030d0029f0035f002bb5b9ed4738b93366967ecd0241bbf27e282db62478658116ea8326c18c8593c1039d7511a8497fe35d814d2e9f95d050d5dbcf1c0a14a0231dd9c14d383be68100377002d90038f002f79368678df36a63b2e649005135b16b0886b0ac6181515bc0b4ffe489a3fb6cd02bf1655fb0e69454d8f69a05011128697d398c4f2cb340a2a1acf78d563d56bfa66813b16ffbd06a12b5bb8a4d03a90217d4e88eb5ea68a05a9c363c8ba326398904b02418ee9baa0b0d05d96381830356f83e448ee89e49027f18fb154815cc9482e581996c12b9f494b5451c501f282e51b56a318e082053c0fd175c5e3ec7e7c70230d4eb8e5e88bee698a0610fd092b67e3d39ac302948d3653eaa40c9738a050d8dc24e94190fd1b140bb060d3fbda3036cc22814debe127f8d9aab810c06c267cd1f4840381086055295f903afd2cc825140ac6a7566ece53221b92481a459e1f91d5e12e66f1c0931e57493e14ccacd6a9601272a3ac179909d765140a7f04cf5fe5984a66809605196d44757c5366c4714b02fcbae6157fc1985be09204c449f017596e0fc112cb00e78beeb9763f532a4a381786c77b4fc54bd26c832c0a641f6968f414abad0f96033f29751ff089c3d60b240c4466942bdf09e37bf096076068043e1f3674d5bccb028a72333da7d7161a56381003a900313003c30033168c50a67cb313f7b720cd02dbb6a273964e3b8c14d9a05023f15a45821c7b25acb0279963bdee89cc9c4c3e5807a3bbdf5607b2ad6fc007afaf6508a6d8814fa5b2ab2e23509f94c902bf85a6be8c2cd63ee180d4d701f3665ebc9e70c0ad7bf2fbad02218a598e0576840d02f937d7d0b140801ed801cd7ffd37ffcb80002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7685259612) (instOfNatNat (nat_lit 7685259612))) (@OfNat.ofNat Nat (nat_lit 7688888880) (instOfNatNat (nat_lit 7688888880))) (@OfNat.ofNat Nat (nat_lit 26076787568432438990095093290469399878501950885909730858471999232649938713436167389842496504569219484542580044946051090289823503904867336552043078355962399725962028538724020705842318843511717275841945929966393650429645671510037938517965278078160596127343480278666946625524592054576949655136576817447444245793057644054132578654410382880460252680380609653207534677915894815556375106916839398581369099963405629247023711097927018641325733405971036781352476760186632493223371355481087861219807581699496185772498511593244951270605697852212059323651064853694555367202597009409401557012006459779575619646759884868947571161510651872090752272919741442738300984366014121884497938708047780725217697590890611039199923608877644300025666289116535297474305024664028195851515869691908910876231657421475940008863532863153052317746588183576234261201710098936659117676168961717113231872375018738752259015999814478580850156380204753261227408573195757557067568027212030174995469617692931849646734964990320734143855846886892701362274892050370930301119972141258761641433449440105978545657139820508550771971858191296786361143012167234644219748157054438133700965457708115880787302645593240052018424317819867610479746985886495049865485015431986790902782455441915249450111989987246266275913104275644155225751812389448097045026000419308866126736751345377046575421141621215561408282692823486080837193517326050173899560486044349977827461398151684811829766764666294712120808709183182950144908108967339402863721774909702759776104602749441376988271823261237404743788706390166395453047626573194667909820887489176011268153136676804220105345764687797425161934054659073800043322957441157710649141760181508015490968004010485267654371620338698940577794124295781632416730697750523180780515674550210996111518823352614863786005251242653189231272102972583377606129929748135253695187577857705155013882986525870890761306510315295344993600145419176433289581621898031023357261697909042865160072350276083299307003739694379090891110671877207536762769398175104115045705736846470050845483306319079728370092360455015315294663509279289388477902866050635780882176171560449488467126014443025856668930087937549219169470489733393477561784729601) (instOfNatNat (nat_lit 26076787568432438990095093290469399878501950885909730858471999232649938713436167389842496504569219484542580044946051090289823503904867336552043078355962399725962028538724020705842318843511717275841945929966393650429645671510037938517965278078160596127343480278666946625524592054576949655136576817447444245793057644054132578654410382880460252680380609653207534677915894815556375106916839398581369099963405629247023711097927018641325733405971036781352476760186632493223371355481087861219807581699496185772498511593244951270605697852212059323651064853694555367202597009409401557012006459779575619646759884868947571161510651872090752272919741442738300984366014121884497938708047780725217697590890611039199923608877644300025666289116535297474305024664028195851515869691908910876231657421475940008863532863153052317746588183576234261201710098936659117676168961717113231872375018738752259015999814478580850156380204753261227408573195757557067568027212030174995469617692931849646734964990320734143855846886892701362274892050370930301119972141258761641433449440105978545657139820508550771971858191296786361143012167234644219748157054438133700965457708115880787302645593240052018424317819867610479746985886495049865485015431986790902782455441915249450111989987246266275913104275644155225751812389448097045026000419308866126736751345377046575421141621215561408282692823486080837193517326050173899560486044349977827461398151684811829766764666294712120808709183182950144908108967339402863721774909702759776104602749441376988271823261237404743788706390166395453047626573194667909820887489176011268153136676804220105345764687797425161934054659073800043322957441157710649141760181508015490968004010485267654371620338698940577794124295781632416730697750523180780515674550210996111518823352614863786005251242653189231272102972583377606129929748135253695187577857705155013882986525870890761306510315295344993600145419176433289581621898031023357261697909042865160072350276083299307003739694379090891110671877207536762769398175104115045705736846470050845483306319079728370092360455015315294663509279289388477902866050635780882176171560449488467126014443025856668930087937549219169470489733393477561784729601)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece266_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece266_q852_oai
