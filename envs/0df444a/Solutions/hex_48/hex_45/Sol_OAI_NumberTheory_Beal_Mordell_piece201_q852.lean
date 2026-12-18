-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece201_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:46.324991+00:00
-- url     : https://prove2.me/submissions/647c17f6-f155-4b85-893b-b4e89d8d9f53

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
private theorem piece201_q852_oai : Chunk 7528936400 7532604732 :=
  certify 0x1936d319478d6aaebd22814690f1645550e31f671c088ab3d7264b39820c8605a17bae59ee0f73a2514097c3c2601e09c481a849606f6616db6a56469a104092c9c5d59a0000a5de28142f3ff9f44a570e0fc0ea350a490ef214427e054291fa71310cede820cb028f0e42e6b9022ed246920541f28118db5fede0071340b80e476dd1e3cf2afa7e68149bc3eca1b7f154f63473c0c49874b7a7cc248590c96052b65afbbf99f1e97c553408026c80241b94df51d6599f02bcc1e68144c8591bda20df3b47bcd01ebb7fa6c390d9efcf36581321930050b1bf554248d3c097a35b4cfb492c73c6996055abfcadc3642e8ac1d4b02dabec7197e8cbbea3a38139453630b32fbb96191c09b37ed70ace2bb7b17a4814cebf8a2dd5a399bd02201a7b90285d74733638126663be46203ac5e445000d22511881cd649f08a04e8eed3d22c1dc3dd301cf032103ae3145a31b0746e5810051d004a53243d1d39dd59b6201d2c09450c63e5cf7777b438e05803e1e1cf477fe26b47036dc2cf5e9f4949e37e38135eb12580b7ad5c36ee93c08029e802639aea2129252371cd7a466813157b72237041860df913c08011ac6a355b973c1364813029c782de15a13206bcd026dc7da54a8d07a1122e5810ac35512d0739883c1026c0d8ab673e7cfc98292051476f7156952b6f65c7028478af0d5bac2472c62581669af9ef78fd649070c0a2cd6277d5b41f1f58bf9e0601883051de36d2cde6f340802ad8027498ed78dfc891716faaf39e04ad4ffa66f68fa9aefd4b0251ef2f0afe2f838528e5812d4d809f56359df0b9c4d0296b4694258e833578ca58117cafdc5798389b2e4502306a6608c98c470668a04b20d3a71b19fd798a94b02b517f6bf1d8d107204b3347a20b35155d0edcb0271a04439531c03583d92050181cc3b6fa23c8a8c7027914a8842dd5d650c6381172ea4a46c8570dd645028c8a156768eb6be6820505866cc06b025a40f1240a0b1fc695f5ed158112481227690685a5cba77c349034b2ae7d5ab1fe33308a047a828b7b653f81ad55240d3aa645ff695ad64ede481b0bf267e5f1ddecbd249029c4286891e534ec65819a052a11505a1e453524d2d4f0238e5c1b3187163920025810057b0050b2508ffabe301fe538e813c0d125ae7c82ab2714386040166c014b4ac0f6ed8bf8e8c664fcb026eb206b8fe48dd352cba78152434d9d789b58606c502890782f21cdeaf259865813eedc8ccd6669bcc00a4d02558a051462307f2daa38137b6c8419beaeb227b1c0ce14e934a5ff8095a081df44af2bd337e098fc0802dd802c07ffc87ffc0800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7528936400) (instOfNatNat (nat_lit 7528936400))) (@OfNat.ofNat Nat (nat_lit 7532604732) (instOfNatNat (nat_lit 7532604732))) (@OfNat.ofNat Nat (nat_lit 8012558521915544642957665091409516101080957535323798567168672654283323124953948781193766432597244794494084690618635423343968651405604057125010592940850273493539022965017123283969196017913146739370287473602420675612154038254144746890404571692412936296923148982205378602806194592795861563715707487280145910142484125672323190985508037446342908295995522939173652599299700577727822672705892617738466399434654077168710674193521195642016186732088767950587479492356820226162137143085955237433863392341410386037722899393782263956040928887704732587202158727647239425948939419557879355087007033827624982892695756720238505297554948816374485892112090304025435833892291440290310176054343971656935064267572010779195295896311420085906474364869856076931299345552854166084084488536023850525048354023367456194868225838166840868344257590393551037516657750299068142733538326741306336020412245539447071519193295124320337554488132141473364166495671975222952831250058905488450313357613006791496733676288554239575752305859985265468653778449246475284873221816433385784402483332749292632859803393522588142317079131939147193138996495014368201911095088663456130469092495069911762235061086405741076342102133077110993682604596808115264534575466806844123658832579163462578947575350576422083040529188031763410002286314507655778055087735439447254832937915396305319022552871200269641359838317736985315408549140531135076104032706804607225475199585169627718499970772243414496815302015987983070932750122859720062311634420290410072907856181523393804696367113620379172062582619630087510672565633577287409591720418519558056834288066832721834049175773273629207876267635627783801242716298843539185381133498086110606978401270880611250471283538131884090384303158886823367084785040891253017619880862849696086635108380000422649701146585347298112993958480054006831643037760870750799842380585210253639211573866736728876160850145789630885040770795630416300967802021277656875517012401298454195995527791360364024603948602746402438173000805670512562184392001306910855536755803757570556770063384035236713865382790369446254044341796527869710079802178837521983881485845273560998383395244714645975046700363739678236671820027737680190890069501255335182962482602501812928033384409221447662903739729160113911123569252261955333060205432049007520532791944061312377397182465) (instOfNatNat (nat_lit 8012558521915544642957665091409516101080957535323798567168672654283323124953948781193766432597244794494084690618635423343968651405604057125010592940850273493539022965017123283969196017913146739370287473602420675612154038254144746890404571692412936296923148982205378602806194592795861563715707487280145910142484125672323190985508037446342908295995522939173652599299700577727822672705892617738466399434654077168710674193521195642016186732088767950587479492356820226162137143085955237433863392341410386037722899393782263956040928887704732587202158727647239425948939419557879355087007033827624982892695756720238505297554948816374485892112090304025435833892291440290310176054343971656935064267572010779195295896311420085906474364869856076931299345552854166084084488536023850525048354023367456194868225838166840868344257590393551037516657750299068142733538326741306336020412245539447071519193295124320337554488132141473364166495671975222952831250058905488450313357613006791496733676288554239575752305859985265468653778449246475284873221816433385784402483332749292632859803393522588142317079131939147193138996495014368201911095088663456130469092495069911762235061086405741076342102133077110993682604596808115264534575466806844123658832579163462578947575350576422083040529188031763410002286314507655778055087735439447254832937915396305319022552871200269641359838317736985315408549140531135076104032706804607225475199585169627718499970772243414496815302015987983070932750122859720062311634420290410072907856181523393804696367113620379172062582619630087510672565633577287409591720418519558056834288066832721834049175773273629207876267635627783801242716298843539185381133498086110606978401270880611250471283538131884090384303158886823367084785040891253017619880862849696086635108380000422649701146585347298112993958480054006831643037760870750799842380585210253639211573866736728876160850145789630885040770795630416300967802021277656875517012401298454195995527791360364024603948602746402438173000805670512562184392001306910855536755803757570556770063384035236713865382790369446254044341796527869710079802178837521983881485845273560998383395244714645975046700363739678236671820027737680190890069501255335182962482602501812928033384409221447662903739729160113911123569252261955333060205432049007520532791944061312377397182465)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece201_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece201_q852_oai
