-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece473_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:41:35.327477+00:00
-- url     : https://prove2.me/submissions/a87e2107-793a-4587-b213-65dbc4837e4e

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
private theorem piece473_q852_oai : Chunk 19280671048 19292659432 :=
  certify 0x5436b71f7fecb3f56e63810006700040c5aea0b1be072a2269c4d03b59a2b867172fe503e380d88771ee981e35c5adc900ace3bcecc8e54ca63be581379ca9dc5e1645aa01c9036313e6e1613b8d99709200830a74a99538bda80f24097cc53db1a2a6f4d7f8e01abb20d1f5edc9ef3c300a998a2cdecfc5caccd9206425d362788a05ed73140c6e429fd99dc579b728e040028c000f3dbec2a59e9db3c075140c5c1dad50aea96593de481894c172498af3465e8c90308979b86acdd804768920078c1b83f6aa2acd3fb240e39808e48a643c415b8e0201042271fdc6fec884700929c75976a0437927a381bbdc98f38b5017b7c31c0de426c23f03782ba9c8e00be9490e1873d87eacc7020015600070653dd0ad53ae0be98e381a1328173885cd0cde4d2c0f71a28e11030ba2faa8e01f6bca011e289e90b132408aa8392461898e7bb8605984a5be9e6fb26c8f140d273bdba20f7a9a04e281000b10003596e6a32f847d65d92f32c0a4e913706eaf67c5cce481eeb8e667812ef723ec5038aa0dacc24958c5ff8a0196a26c0325b5b56bd1402a594cb1b8b44616b2281000b3000310c2d8647ba940c5f20c90181805b87792e9c5dcaacabc9035a226e7731b39607e4658146d6f2070418db495432c0606170e522b4a50b6799602e516e4817667dfcd9f2402f5622414adab910f564802087d53299d32edc02a809d766ae4ca2ee22801520d27ed5f849feac502a3e2b828d052eddf78a014df37729c89247a17140576829e855d5f1f3ee28002b3e6d2fad62936fc03f0c54f3f391c49008603dddeda59c9f090427140728c1f8d721b95e1362809437f6cddd7acbb900ab2f8a55814665b80cc6f3ea7f434b02cc100f998afe4803ab05d81bcd1a08fdc85870ac101ee5817ef8e51394061805828ce98a4bc172670c0e8056951b3e8024e6081000b70002e1a7406102e8ed145871c0ff3cc223fadf807478604002dc000aed3583e5a2ab50e3afbcb023542e89162a7606c4e380c0c06f353c295a5cfc05228e05d5ba850fcaca52c924702b0afb1f1612f711c9e3801e6d2283dfd1319e74500d42b7c3cb3d58feaf8a0146b1c78a52bfffbbc3000d32e78b5ae3400b820434f5e27cd93deabb0228368b6b0a8e4a15f80c5a6bb4d4050239afc0037b83cb5ccb770cd2996013526f560cc6056e4050d8468c7aa0c4dc81c72dbc9ef76ed11a12c901251cc552b368aeda8f9201b642f29bb89ceb7bf03b436bcd12b255bdd81000b700026dca6c37693e099e1031c08005b80052800148000a80004800028000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19280671048) (instOfNatNat (nat_lit 19280671048))) (@OfNat.ofNat Nat (nat_lit 19292659432) (instOfNatNat (nat_lit 19292659432))) (@OfNat.ofNat Nat (nat_lit 17462661156240755689677695171517109953336261163295635604808163261003390401810836551290561366388784500742682174390394130351110207590535544108790390398120279227955868978213294434685096560472061569439951060049972886343372757683848643904734235203931419817571336359342795086328373934834474287617677398469872657336311734205807983841483745898468539131831498256343934935624105864107168848299670803206690553823592294529801364448511256680727366219471573917102653655221519460549040966654948262943011061427484901272971072410519388642066480281787444453444181514617348608131904681643641330330313827389796653827121421671860418303798257657074275216751852285405024999927996450277334154462107559235985699765293541948260845951287333115751878470756087504188903883162306281829819429453499852129875683062732901222000610470829367991913731138536876530889174235798669563564022116642724735465454377301456857521979981689157124247418078358462516045029203498614221266768616726241858091039176708027536699749915231834353215150242547168627646432558320401386382034733568405749737147151447054407958732781890219751065368954327720255740648833109083154660334197317457050660154746826739851761668664440988172819557021977020947648872522983270718487757621699504647819883757419837973740898487513761851223388653294815879688368368059691043072307293934974651049749846619679439513431793939002419036999400882838821461646008668447924737461899764194696626867859485847142181227625315440792294966005418962489918405520585155986899107936137350212570697200426037636457791539952600762103447038274368108220592499331800463205841565854387531373537876898428833518795649778625687656447235527613941595237066771454970837319329069684587647918817849518940181293279178777013701645550353753757095439731763111077121496457274723297465107004007948872201958476755263942720136111428920780671268341973472059486824219691955769388100209615380633916820133666820088786500372686310372386750488916916879789903009640590791664634857843752361910632362573931930472002365231734491531768873190658978851447177385478081008330239998780436996992390412408242286671507545572121270620985278132803405515010475997912113438595585330880264185931797866574319569077019986722815566868285773188726772508644757386009091941805248685695228956857663701916319748) (instOfNatNat (nat_lit 17462661156240755689677695171517109953336261163295635604808163261003390401810836551290561366388784500742682174390394130351110207590535544108790390398120279227955868978213294434685096560472061569439951060049972886343372757683848643904734235203931419817571336359342795086328373934834474287617677398469872657336311734205807983841483745898468539131831498256343934935624105864107168848299670803206690553823592294529801364448511256680727366219471573917102653655221519460549040966654948262943011061427484901272971072410519388642066480281787444453444181514617348608131904681643641330330313827389796653827121421671860418303798257657074275216751852285405024999927996450277334154462107559235985699765293541948260845951287333115751878470756087504188903883162306281829819429453499852129875683062732901222000610470829367991913731138536876530889174235798669563564022116642724735465454377301456857521979981689157124247418078358462516045029203498614221266768616726241858091039176708027536699749915231834353215150242547168627646432558320401386382034733568405749737147151447054407958732781890219751065368954327720255740648833109083154660334197317457050660154746826739851761668664440988172819557021977020947648872522983270718487757621699504647819883757419837973740898487513761851223388653294815879688368368059691043072307293934974651049749846619679439513431793939002419036999400882838821461646008668447924737461899764194696626867859485847142181227625315440792294966005418962489918405520585155986899107936137350212570697200426037636457791539952600762103447038274368108220592499331800463205841565854387531373537876898428833518795649778625687656447235527613941595237066771454970837319329069684587647918817849518940181293279178777013701645550353753757095439731763111077121496457274723297465107004007948872201958476755263942720136111428920780671268341973472059486824219691955769388100209615380633916820133666820088786500372686310372386750488916916879789903009640590791664634857843752361910632362573931930472002365231734491531768873190658978851447177385478081008330239998780436996992390412408242286671507545572121270620985278132803405515010475997912113438595585330880264185931797866574319569077019986722815566868285773188726772508644757386009091941805248685695228956857663701916319748)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece473_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece473_q852_oai
