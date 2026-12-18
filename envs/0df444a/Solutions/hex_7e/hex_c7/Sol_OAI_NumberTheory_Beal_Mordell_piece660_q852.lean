-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece660_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:01.650762+00:00
-- url     : https://prove2.me/submissions/e68ebf4b-0005-4b1b-908d-e64b217443e5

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
private theorem piece660_q852_oai : Chunk 37701447621 37728462756 :=
  certify 0x42e8cce013574d89258a0121e1259c71a76834f6dcf00d13b70f89301f10df819ec2c00db61937b2dc501e163b82d1e52a84b8201521cf17c111916a081768d700184309565f9c969d86ad5d8433d81db33dc7002baf8538751b3a7df81000190000300051000009356f50efe3adcec2332c073e59f21466083cf716960641b936a2f171d9ed1d240126fd958d3e0f2c775e480e694fe596bf933b56c502cdac5c54a4bf308da638016aa4406a4254558fc0c2470e31e1e804ffbf8e001b4302bfa49204b0c301bcb3a178aaddda86e18034369d083a54c0f5c103ecc7c6ca404b16f8f859a01c74e89f5c55b0fa880b3403a2c9728c45682dc800b0c9b9a8a03c422f2c903b71f1643960b94e49e381f2a1a130c40cb57bd014180a0c00ea0ab4c50a9963d478e06123117ed3d216f3b00a4ff8a75b303ff5b88a072587e01b29d9a2bf04017f468a9fed5c8b10b7493ae06fc4e6083e01e86e3dd0f25208a1976dbc6d8e0624a551f6608c314043002dbe111730bbf0269e920769c725bcc0b396ef40dec687e88b437db4e628035e070c9141f6dfbd0016e38b6ed6e00028223808cb2e5a93aba30e2000a2000020009e000005459bb7f235776b22365818e8c58eaa96ab2ed6ac90269394c5751f28674b8a0297aa27bd51441c182c7009ad066c38b1a208ace3803d65a2f333be5f8470c032884ab1c2c61660115703c4653355219d8cb035ba0d504388eb599820172ab7cdb5d97cd37bc70388f248302a5740f7a06dd7cd8d48dc661bb00f6d296e086926858eeecf6b81d45d1a485cb042dbe50602830141810004efffff0004effffeff728a23f91c88e07d490257373b76756054279e9201ecd03768c01033248c700856aa04c0984f1fa98a023910b9d699fc0ddbf031339dc7a919f53574919a0657863604abd4a6b0104b021cb47b44d97fc01f28a03ff5f4d7b47d9cfbb004442a0590c870cd3792e7819ac65f120998c368ac501a60586de624cfab5ee38058323c77aaa74664fc03bbc7e7838456a54079e71ae070bebfda0b987eb6ee00099ffffe00099ffffe6f4c611ca0823cec563806a636c45a08ead3d0ec9008245c633f3d4d9805a979294d3aa6a54bf1c0a00621ba6926479c338e004b475958a81bb1170407bc3be11597e99c8862802a32be348bf1f10f6c5000c120e8a7dc99b0b6180897eb53943d6a52eb0c0c0e22ab1614b57a960807d42b34fb2826dddecf2c0f0e2831a986382dbdfb960319bc97a4a9fd36e401e9180cd902533d738601c750fee36595236f4037569472fa5c24997e018368f1c14604b3bb032291229b0a96c68f78a068ba7ee250dd619c8c300aa6eabfe3340f1e37514baa07ecf3039a945edee3eef6488bd942e30930746681c97b01c563ca41fafc0258a386db348cafb5ae4815c493b56655c04aec0800267fffe8002680004800057fffa80002800008000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 37701447621) (instOfNatNat (nat_lit 37701447621))) (@OfNat.ofNat Nat (nat_lit 37728462756) (instOfNatNat (nat_lit 37728462756))) (@OfNat.ofNat Nat (nat_lit 122973208964738435169660399011094903991323075387436292533587418253981022694662834205734323347481713627939964371390558050888618001166588541473344479462079695655208077017235247159173386837351266812310424806518560663922695945641911275715444459577923868966439995899952612182650905635438023414502364700092571910445154906109295406167322836217086960245450608944134819222234538290180868939774763992690741137635496269416345746450641410323792561780242308253562259687225251060970041312201126090316728152629408284355038351054113025037873650738708321080768419634246730949661227112911770901196068637466219505710230766586356469878275893293532238051693774244499219968033384361459620753648516963069208930800245207986919085809292475083808339301923043709840162542524858635660874558730598778725649874450263147076410805213080795541699198627355780709240124416807612090444553998689764969184808056403475630471400602385255372236148132888335925147179080513811108794074187632341628721508076306777067380417286432001559152216179001083732531605979611465459659414235874239050229796230354374106667261884791771578862009505530961848971591857192531724812001527198508341863924647326175239717929813807071926668235763229691417535958331872717860468311463104896677766841747961210443474775191996333418539719278280212356353512380711353811653528294285172128596074434321143483009984387169382342286120573289001858648885235585716774047505382368353580864913396397357194739353215521009121416725261945049338326041940378578770518560109440573210239848785965078358151782505804822782025512111844631109720004954427189013092100525283481405479812410127308557560589230071538499708455101703613583197355071091085756445860359445215839306459091908246746639628426353504559697091163017617380518853227957797268058646913735362262627530441902625201691027004936854085592944024459670144460035481825367794691035075157893265041320792516829126812483349850723146753815989050936701182094727874057526116729047928617042763387816645276057171104169623207272997070500900748320441093860869835624456677264996180952543273268513870182926983352264713317101075558389533353920748226595723931138280917556958374774301315400941681100707305840402186664084856351944640084442981831478013945422637767311452805295655198210507090942148799924393955944534022232310461307004081873966973870299248880394282649776990760476737525067054141980448049340129030374545285220878236138476435758627617896802662079020952085078316802417482176853201211604762368523553498040741785989951121772637680491632819106494229811742330682300177829581959987209) (instOfNatNat (nat_lit 122973208964738435169660399011094903991323075387436292533587418253981022694662834205734323347481713627939964371390558050888618001166588541473344479462079695655208077017235247159173386837351266812310424806518560663922695945641911275715444459577923868966439995899952612182650905635438023414502364700092571910445154906109295406167322836217086960245450608944134819222234538290180868939774763992690741137635496269416345746450641410323792561780242308253562259687225251060970041312201126090316728152629408284355038351054113025037873650738708321080768419634246730949661227112911770901196068637466219505710230766586356469878275893293532238051693774244499219968033384361459620753648516963069208930800245207986919085809292475083808339301923043709840162542524858635660874558730598778725649874450263147076410805213080795541699198627355780709240124416807612090444553998689764969184808056403475630471400602385255372236148132888335925147179080513811108794074187632341628721508076306777067380417286432001559152216179001083732531605979611465459659414235874239050229796230354374106667261884791771578862009505530961848971591857192531724812001527198508341863924647326175239717929813807071926668235763229691417535958331872717860468311463104896677766841747961210443474775191996333418539719278280212356353512380711353811653528294285172128596074434321143483009984387169382342286120573289001858648885235585716774047505382368353580864913396397357194739353215521009121416725261945049338326041940378578770518560109440573210239848785965078358151782505804822782025512111844631109720004954427189013092100525283481405479812410127308557560589230071538499708455101703613583197355071091085756445860359445215839306459091908246746639628426353504559697091163017617380518853227957797268058646913735362262627530441902625201691027004936854085592944024459670144460035481825367794691035075157893265041320792516829126812483349850723146753815989050936701182094727874057526116729047928617042763387816645276057171104169623207272997070500900748320441093860869835624456677264996180952543273268513870182926983352264713317101075558389533353920748226595723931138280917556958374774301315400941681100707305840402186664084856351944640084442981831478013945422637767311452805295655198210507090942148799924393955944534022232310461307004081873966973870299248880394282649776990760476737525067054141980448049340129030374545285220878236138476435758627617896802662079020952085078316802417482176853201211604762368523553498040741785989951121772637680491632819106494229811742330682300177829581959987209)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece660_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece660_q852_oai
