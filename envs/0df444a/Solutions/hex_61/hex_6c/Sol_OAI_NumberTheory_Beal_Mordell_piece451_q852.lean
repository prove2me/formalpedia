-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece451_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:44.935078+00:00
-- url     : https://prove2.me/submissions/a770d23b-8928-4825-a68d-7f5ca5d6d3d4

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
private theorem piece451_q852_oai : Chunk 18961989800 18967958173 :=
  certify 0x14897d552eafddf6425f9603af845cbe19b6e54f405272b3eddc52ecdfc78e0640086daabf6b1bfbf0083ad63e3e63f935279367809cdef4c451ad6cba948e27b99a574367ae8e00e249e0ec58a3a8e4025de841369e892c731d9606ec78545bccfaecdc28c356dd01bd6c7a00b11fa75943bc944d18da9d700ded5feb10a1355b7a60fc634a2ad7fb11f672c066259a6f5b4d6c000a400003f981e070d8bc8d673f3340ce0023239a0f2cbb51a4811b58cc6eb9a36b9785c901d77695c5ef9f9ae08e380c136ffa78c7167cbd024f1f8a42109923d5f81ab949302b7612e2830c02d85990415226749e8988b3b601e544c325f860103aff08c3e4b2f4781f18b9e5802b7a3daf3fb4fadfa1bbd1002a69d7a00f33d978baa62d053b6c8b0afc038ab69ae22b55124a4bf6881e6d6e67c6b6e40dbce4df30dadcb3e0827539607b39a4134304db98304023b7aa0e792d94723734b6a81965c455d0b4cb0e81565acb3e418ef672e3804147707609a8c804df22672a81aabf8206a3e6463a8248004e7ffff43d3170afeb68341a6d96069ce641079c2df03e247039d09064fbc5777dcf8a0490b3965d8498a2f45140824795c6c1cf5b69608049f3e1d4172f8f2afc0ab173322591c182c9e280842f0ec17cf517ae2b52c08f00452a60de19ec48601d01cef339db2f03be9ef0a4e3df24e474920653fcab7da56a69990403e9aba1170a9ac5df36bacbb6017d1af3a7ece24d3d21ca49ebe5348e44450e681bb9ea773921acc8a4c7fbb3b0195d30306581b3929cdf4703e2fda4500888341d5ad8a099b2c3be98153f2606fe1004b4e08adc8401f624b247c5b6781e96f007b65cacca00135ffffe877e4aa37e205a08bae580d5b6c993734488d1a71c0ee431cb9f00a574bf9e48061d7d737879dcdb9036f89ff5060d1760f839203143767c9fab6a86b14700383baf449c59eba0ce3800cb41240d0ec3526dc5035cc251251e8f4582c63818bef351bac74b722031c0748e70ada45e6349f8600107ff9ec43bb6dff0400d8c1100ffec2f226080154a98737d0ebc8841011068c41e67b2140df8011a846c69f20786efc0fd16165adc0f44b5e805a2d2af9558002cf72c90373448fa28afdb0989e380413c0ae2ccc948dc057e89ee278d747b60f8e0097913f90d12fdb700a1e4f8a50b6632e65021a20643be7043eb726ae3d0f23272a4cc39a970c09603030380203001953bfdb77bc605f09968c49c694c900e9f183784f61e71c1744b6b8012b8c1a253466cbadf20a0f1c0a654b7818e010ac5696def6759352d26d300b4c68a75c40861cd041587f549811b700e8888582e380a817d319e981d6402df69fb799b8fbc74b05bb92127ca34e3816e99039741294a6ec00bad182979e780ada69d688187609d2212ac0edba3b76e217ebcfb4bd5b648033ff28267feacc47808afa9a1cbeebc618038b483e902db5518c10064575163d1f60337eeaf07b206590682697f1cb2fcc9b0fba2c7097d47cfbba20603a9e62dcee5b2d45a47f1fed19dcaadf8011f8141ab4a8b200131ffff90e014fa55736f4152f9207c684bbb788bcf8670408004c80026800027fffc80002800008000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 18961989800) (instOfNatNat (nat_lit 18961989800))) (@OfNat.ofNat Nat (nat_lit 18967958173) (instOfNatNat (nat_lit 18967958173))) (@OfNat.ofNat Nat (nat_lit 67561361136562246736822859624218503099505528276732320988589082854170607237902268248329124774230428059562042838199999948398086432737071449544023935191172431112956748964896756415644689070297542600286089696977535922467000815543345432848322449790893670588897096139781137500653795528921057555261887431822244382642487167378220958836557552121194235293806291316047912543734289842754810219117260894823164866635478161880539663692364398340873424650500145075822677235933506097680220436970304301438661530562890801854476467685368154953947382540715291568850529995766395901539901219169676742792114762557116971087674472774587506374137047419775723513611710877258406541395253531105684513389668761782320715202319589531114555412662878673676020225482209261525026231844440316840510307823718229263429867969296933502350875824161527937799865961823004262306282652802392060532234809846704194158713177589134554558790085208959960816201247633237239307714735581107538756277833272027708781049009468943656408020518523165177601371832814547886344888544747403986465173430813684925112899555666541568474090177453739219157063590158206329262698979243530130389373602961331193158956670797929887936762335723902832928479961481996661569944045254702341283294785417489855430081489917442229100189716597447792856754107520150700409792977677085159853608804459444444784997970865443968146543834430633350941533136339656816616360601472777497408652444229861354151034965155876114503083257977372611676606089056873353782138435263649966578057110341206581470569571151843603072314440008348900032391382984676754347961557312991319890861093162335337064845811570303474600015460559491278881801831330184134177392299073478529284889711321105327587759976915312523229591337009257355043786698888046348333088447235647074692384157174231647481883652730454189343290348518662186330133045193733554916015896106836836805533688024054211070615759119158037279285496270220285122733634108643868972759079484123459926211161515690329727097542369135018739827965756206383665649338342371180319208408767006122337417459616727709201736434752007957567224779303967079498014370143682377648047744732831155735644643111493458925699766243439609954440447403938712421725125365089710100629754730765508079501018089112851453645251448245077868275362427107960560978741879612302537683690677419451832928513630900498793565639451004806842535375831342624753593188336786459759007247122062170052109746527256066010098550742585501664513596673133704578724832723427572729657454860568751130455789757724410084764143902873519038938422935031223873276829128043527899553305992405023543460295819616781179663577437833138179388468637956192579974672194335627891806486906184929607537058711221906721543150546394894483707077095795716451683001144784081219811057557700561631110699119217198473461332205334030512216866820) (instOfNatNat (nat_lit 67561361136562246736822859624218503099505528276732320988589082854170607237902268248329124774230428059562042838199999948398086432737071449544023935191172431112956748964896756415644689070297542600286089696977535922467000815543345432848322449790893670588897096139781137500653795528921057555261887431822244382642487167378220958836557552121194235293806291316047912543734289842754810219117260894823164866635478161880539663692364398340873424650500145075822677235933506097680220436970304301438661530562890801854476467685368154953947382540715291568850529995766395901539901219169676742792114762557116971087674472774587506374137047419775723513611710877258406541395253531105684513389668761782320715202319589531114555412662878673676020225482209261525026231844440316840510307823718229263429867969296933502350875824161527937799865961823004262306282652802392060532234809846704194158713177589134554558790085208959960816201247633237239307714735581107538756277833272027708781049009468943656408020518523165177601371832814547886344888544747403986465173430813684925112899555666541568474090177453739219157063590158206329262698979243530130389373602961331193158956670797929887936762335723902832928479961481996661569944045254702341283294785417489855430081489917442229100189716597447792856754107520150700409792977677085159853608804459444444784997970865443968146543834430633350941533136339656816616360601472777497408652444229861354151034965155876114503083257977372611676606089056873353782138435263649966578057110341206581470569571151843603072314440008348900032391382984676754347961557312991319890861093162335337064845811570303474600015460559491278881801831330184134177392299073478529284889711321105327587759976915312523229591337009257355043786698888046348333088447235647074692384157174231647481883652730454189343290348518662186330133045193733554916015896106836836805533688024054211070615759119158037279285496270220285122733634108643868972759079484123459926211161515690329727097542369135018739827965756206383665649338342371180319208408767006122337417459616727709201736434752007957567224779303967079498014370143682377648047744732831155735644643111493458925699766243439609954440447403938712421725125365089710100629754730765508079501018089112851453645251448245077868275362427107960560978741879612302537683690677419451832928513630900498793565639451004806842535375831342624753593188336786459759007247122062170052109746527256066010098550742585501664513596673133704578724832723427572729657454860568751130455789757724410084764143902873519038938422935031223873276829128043527899553305992405023543460295819616781179663577437833138179388468637956192579974672194335627891806486906184929607537058711221906721543150546394894483707077095795716451683001144784081219811057557700561631110699119217198473461332205334030512216866820)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece451_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece451_q852_oai
