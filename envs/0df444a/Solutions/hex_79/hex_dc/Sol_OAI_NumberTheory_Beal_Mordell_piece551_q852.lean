-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece551_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:18.218637+00:00
-- url     : https://prove2.me/submissions/d6f251db-c3be-4ca5-b8b6-c61e52035bdc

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
private theorem piece551_q852_oai : Chunk 26451802120 26466519584 :=
  certify 0x1cdeaa7e0a505276de805b4bd5f3f3779ab90382b67aa680b5f7e087920504051a2b5318a12f40800267ffffd4aed4903d5b4c2d136960736471b0b76de86383c703b56aa0ec8d5d5b0f58a070466fb23ee6dcfad4300df256ea3c6699ed5f80d311d3933fcfef12fc019c5e31ab7498071be8e01ded98009614d606684b2a4db00581ec132afeecb71fe6d809742082175aca2cb03f6d660af56333109f8003a02b6830dc18e371d7d4c0f62695745518d9a747f10bf983cde64cd68b2c03de25f2b02ed602818600afa22ba238c5727d4a734097474f8f8a4a5d9c001bbffffd1e0f309ac6dd4e027c7027a69be697f82f987a79205bef21813e11868ff2c700da3e6edfc6c198b198a04e4777f41c0c9d02344703f86b1937ce56248321818cb316cfa396fe5c30c0d2e1994dc394fa7258606887d7ed023dd1cbb03d1330b02f1dc9981b4d51929134b191eed72c03bea5e296d6e01a4ded09e01a2f562411c5970e3bb9613970bc979f1caee99e01f4c04c33278b8aba43005fe7d48145a256a0085dce35d2e9d5272d02b44017de952ace25586d8c92a1d2563268af7c502a6d9746b1dfaddb8037d4df36fde3fea5566a8d50229f617fa3525969c9aa1123996b858547f140980a5f43f6656630006effffee74df494cd3d99455432c03963dea11a5f0e8d5cd3da604cac537571191bb6f6000d9ffffbd40da9701826c77a22e5806f089b85a4a3e25e8c5007350c044a38ea504a29200caed7a1fca76cb0e8c7000b75f16a696b8710d8a0571681696840b3c0f040f7df935b71d5c6527e074ba28bb980870b7036b2e38e2b199642f820558987f7f9b7e0c9bf01c900d316e0516034f8a06b580fd7808decd2bf032f91939c0840937def92079f34cab2591afe8f40ac85ea384992276e0675696648a827408b9c702db441e333d0bd70b8201acb3747baf1c68a74300be60d35aef0d6dc7a05121663b603f2e04704007d636843f50c4a58a19606dc3af2d5a7794ae3e800367fffe3a404d031e09a7772e19605045c0867d5dfb72cffcb029aa868f5f378e3e03638066987e3b67d59edc1c500e1d28e9d0453cecb618079f3f376362ca036fc0d1550c28636c7edea6280387b2572e49fd05570c0c9d3000dea377ddc7d5198244dd992b376fc00b6644586f16a02247e4802d4f4544629bb0e6000d9ffff4d523d44cc4dddcae563812e4d056e761bde4bd00ec1c7ad54febaafe61805bd65640d0e760a253c9010a2e1506a247d08df810006cffffbc4b8369f0b40fadc0c2dda0310445f195cd6481dffd6a5dc806eb1870c08003680020800017fff880002800008000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26451802120) (instOfNatNat (nat_lit 26451802120))) (@OfNat.ofNat Nat (nat_lit 26466519584) (instOfNatNat (nat_lit 26466519584))) (@OfNat.ofNat Nat (nat_lit 601243334259696742427167578249423377658205425337912907857211019528097448797496008032333262958510574098621644747739900836209087720062909939504829301546164834681139599373864178463059245537676494079684639846061228844475923499478964471120257886380558168978073131163495962403027227936864361213799911041196018713910770790945783081575651705297558194545832743471071847072855536606442039269577198601678835282680753852639193060178676326436622150319537358887891840143518570805867005945549009400176677527337058534389493435739035768150174861628731593372901239813526656852019755744508133125834611118345941239238187204833716380771512501202694680403449340583738241411258789717759248920989034133891044877913845058955030871372563751195767169204694806923761516188472426374457145842825178243493951624555088928477988602935937274515071212199478767664105825787466152090382191715690569097432721254675929158044533375602461700335061902960702226085398333830451771744960264648067212831832216397245952853837229942623851417714914418398692619515016766067904303963175617157333543548232659528403949793240286055283397355760695197371370919700695305608252310960942483963416213032716153315346138285915172148844684846888064606264347028318855281700141942899725890670918243718460022291919657196603673811026684579913312400933486484327771406057293051968965992883024467935821107438672229984802495880124941020650071774379730670506486980241451206493349898348637835730355715724959326049250802342139870693010073350313184536084292271801444589493795606473510975656021808427026144676718858457228190160986920945809541809568233391767009760493542903543669672610638772337104448460823775205932117230715344463678299703837071964209479719217503760152509005858826526936415707600889399027873966741727676709004893420377697307233455489116444768256342790272935022007066761125729829676038059739972411615960705216689020219682295459427840714321430843222581464093347860644128131081734274756143062483003420610091851582945054683611400270879733643397381399795242795536096093393881713371967444996448823143794001158831005078516776189558712026373157113890426423043764317222018729414890559141140101351123044503010104213476534416646425757295579533410148183649917487175526704211723545575833640229686560889980406431479049362845848518621331776575051520960543312367948343996578404527002318536710) (instOfNatNat (nat_lit 601243334259696742427167578249423377658205425337912907857211019528097448797496008032333262958510574098621644747739900836209087720062909939504829301546164834681139599373864178463059245537676494079684639846061228844475923499478964471120257886380558168978073131163495962403027227936864361213799911041196018713910770790945783081575651705297558194545832743471071847072855536606442039269577198601678835282680753852639193060178676326436622150319537358887891840143518570805867005945549009400176677527337058534389493435739035768150174861628731593372901239813526656852019755744508133125834611118345941239238187204833716380771512501202694680403449340583738241411258789717759248920989034133891044877913845058955030871372563751195767169204694806923761516188472426374457145842825178243493951624555088928477988602935937274515071212199478767664105825787466152090382191715690569097432721254675929158044533375602461700335061902960702226085398333830451771744960264648067212831832216397245952853837229942623851417714914418398692619515016766067904303963175617157333543548232659528403949793240286055283397355760695197371370919700695305608252310960942483963416213032716153315346138285915172148844684846888064606264347028318855281700141942899725890670918243718460022291919657196603673811026684579913312400933486484327771406057293051968965992883024467935821107438672229984802495880124941020650071774379730670506486980241451206493349898348637835730355715724959326049250802342139870693010073350313184536084292271801444589493795606473510975656021808427026144676718858457228190160986920945809541809568233391767009760493542903543669672610638772337104448460823775205932117230715344463678299703837071964209479719217503760152509005858826526936415707600889399027873966741727676709004893420377697307233455489116444768256342790272935022007066761125729829676038059739972411615960705216689020219682295459427840714321430843222581464093347860644128131081734274756143062483003420610091851582945054683611400270879733643397381399795242795536096093393881713371967444996448823143794001158831005078516776189558712026373157113890426423043764317222018729414890559141140101351123044503010104213476534416646425757295579533410148183649917487175526704211723545575833640229686560889980406431479049362845848518621331776575051520960543312367948343996578404527002318536710)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece551_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece551_q852_oai
