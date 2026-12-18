-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece162_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:59.425473+00:00
-- url     : https://prove2.me/submissions/96fc0fc4-8a3b-403a-b9d2-6fb4b09bfed9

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
private theorem piece162_q852_oai : Chunk 3815852664 3816148648 :=
  certify 0x600009ffffec74512503a0066980e258116bc06a0d6480b50d65cd012340e5903e0040b5c29203e73f83e9599b0c861cd340922b7346031437dca42e680e5b60caba3dc28e9dc5026255303c7babfb29e0a580d7d9ee8bfc4fe3bacb4902c1f97cee355c851df1920762722c9ff36d48e9d47021cb2cf29194274457ea580f54036248c54000484d2c017b97831088982f09e280aa0dbd295ee94efa971c03b8e1c35b6dfee0aa080e807e6cb55723a6cfc07b1fd8267905b9d3bc8e0746517217dbf0cc5f43022be014ce91ee4709f812ae28ae9bb86c91741024517d085c1fbcac508a04a588f7d1e5e1a428c302382c0a1e60f131a7a0444a410a36145d1554302068c77bafaa466f5dfa5815fa09cd42f4e90945bd4d0271048e89452134e39479a020092b87c85812aabf00a91986b98be2f4cb9ee58108e5916a92b48463c100ac9f17b23e44f5b626920369fc047af00bf18f0f4b030c5dd57cee1a212d90e5812f93972f3a23cde88d490126d67071f62c4f173692013023355ae0c9724f4083c10930bfa9bcc676a481257a4e6d39303350342d63ccc671e58c2bc9204d18a3a7ad0ca7d3c82cb010e74acf5fe4c4c310a380cfca415ab6fe9cdec51c0acc8350bc4221a90b6e481da16dafef41461eec0bf2e9a9a29049e29418e03f1dad41a11d59a6f409ab4124e5d0e25267a8e04c0db2fb0610cfdd1fd24035fadfa2035bd1bdc62811a15936ddbd432ffcb1c04ac182fbb798e109fa280c5a57e781c79df9c32825d5901f87a793c0826409d7fd006414beff27c59d0c012b792e042e36660582c9dd8fd0c3ede3f0263e9267d9dcba52ce18050258faf5bbd18934103a324b02b2ef140417692037b0b0b59890c09cf40eeeb96e1ec61ed5c7cd960331a418bb7c3ade070406210b8fc2fa9ae7e0b5295ae069c4462b73fdaf36f25334e0bc7a2afd9b476e780867884b7e056b61d4101942468c357f14025b97998b203ae053e5fff1e0b6f1f8f95ad77cc881b6da3806046e14d46b98be34102ac610ed67cf25e3fde920483b7573300116c6d43025e5774e4771cf1238c9204fcf26fa45430b302e7982f4b7dcb8c99ae9202183ac2bf5b567fcf409bdf2ad4fc0a5ff0bfa4818f22c26ac6a4c854fc04fce9622d23ec7d7523f86ae07460b7ad098cb3be267af60eebe3dc38a2817122650d743b39cec0602adaa9f9a29cccba8e04f5c8578677304d383157e909c4c2b516798e0758b1ac7330f21a3b0240ff311ee4df44854e381dc88c762c1ef722ec0801828003f7ffff7fffc800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3815852664) (instOfNatNat (nat_lit 3815852664))) (@OfNat.ofNat Nat (nat_lit 3816148648) (instOfNatNat (nat_lit 3816148648))) (@OfNat.ofNat Nat (nat_lit 1244169226497298506037084488916268274761649238589679135320009744566135499564421490800756825223095961416836900320636747067368107871508626716818080919869291403084580621727196775729763211642508760232825129895555729222210586289150433236525923820955205872336939690170953729935644849627248529385666124356319135546752131244357217923015530294600075734489318676934642160515787288404433595852864274150628352022039563958555598577525030133672543088816781659663158830702701636729353532708196790059211054589483064617916177201807973879538606198807517260830326338492608355289490351880563756914096809653321470336108485860801039010802332856918649756819734228352886611999762853754543591603407398959232295265464917994205765133306506598731363993348649742363376588462519182669302459118628953336745834210387845794393423999601266554050764561692060522094465677756512061854479887480470983563252023229564348309340224889162393278768542936863067515711325654826313554110544036235817135640789718342339443749726321319242597468788671041137300940031954456502962602992470065148559085766022379803542357528849585905518594580958126710653969140232308808802215100126126881317662909551437620758200372120662718453665650488085587874108042779246466604863674776036607411044390754530048095271957345004173806449693512022506209059350846806708848224405701986654596329533869204003773894156215040534550972105827170440249388118781001388751873965935223481054285750016081934770442927875285977801177186162692205099341667786356439757581926485347996284449733881457608101851993312408552806856675890058281825593892813537841398815437362619335854928929169031590932731149658511541539087795479976760324231131690480971497822131591534658245292752027403975920893367474478836933151332962955949829617181183478780829500237268132382186890780830846726975458915051132112237131319179716073090879956619960828884617868607173166332295997452353583462455152980574235006507173827599018518025785229069522961930959321649981638852270540863277669122390344323002046023137069792975553301718554226047435860262446791674814015434810364625855896291615184214327238846137493915914281767370927385620139342792617429915473224917017467003006893482452060773580512177181470017884680484286059529757637436298120734373019735741218368248848257008436098105344) (instOfNatNat (nat_lit 1244169226497298506037084488916268274761649238589679135320009744566135499564421490800756825223095961416836900320636747067368107871508626716818080919869291403084580621727196775729763211642508760232825129895555729222210586289150433236525923820955205872336939690170953729935644849627248529385666124356319135546752131244357217923015530294600075734489318676934642160515787288404433595852864274150628352022039563958555598577525030133672543088816781659663158830702701636729353532708196790059211054589483064617916177201807973879538606198807517260830326338492608355289490351880563756914096809653321470336108485860801039010802332856918649756819734228352886611999762853754543591603407398959232295265464917994205765133306506598731363993348649742363376588462519182669302459118628953336745834210387845794393423999601266554050764561692060522094465677756512061854479887480470983563252023229564348309340224889162393278768542936863067515711325654826313554110544036235817135640789718342339443749726321319242597468788671041137300940031954456502962602992470065148559085766022379803542357528849585905518594580958126710653969140232308808802215100126126881317662909551437620758200372120662718453665650488085587874108042779246466604863674776036607411044390754530048095271957345004173806449693512022506209059350846806708848224405701986654596329533869204003773894156215040534550972105827170440249388118781001388751873965935223481054285750016081934770442927875285977801177186162692205099341667786356439757581926485347996284449733881457608101851993312408552806856675890058281825593892813537841398815437362619335854928929169031590932731149658511541539087795479976760324231131690480971497822131591534658245292752027403975920893367474478836933151332962955949829617181183478780829500237268132382186890780830846726975458915051132112237131319179716073090879956619960828884617868607173166332295997452353583462455152980574235006507173827599018518025785229069522961930959321649981638852270540863277669122390344323002046023137069792975553301718554226047435860262446791674814015434810364625855896291615184214327238846137493915914281767370927385620139342792617429915473224917017467003006893482452060773580512177181470017884680484286059529757637436298120734373019735741218368248848257008436098105344)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece162_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece162_q852_oai
