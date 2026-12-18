-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece604_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:10.249882+00:00
-- url     : https://prove2.me/submissions/51431f74-cb34-47a9-8ee2-77d5f5b631c8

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
private theorem piece604_q852_oai : Chunk 30669197108 30683635828 :=
  certify 0x655a8db37a2d359a1f81b51f5d1f47e83d1bd0206c36ecb89adddb3a180ee747e586df621b9035d03ccd8683642357bc9a01850a1e254b2866190403a8d7c4b3fe61fe01fe480534d7379ed93d8eec0c0e2a96af11977dd98601add782b5bd2e2b2f4018b183e43e094507600ef9a091dd428b5f44158685b0062c60f90f825141d7ed26b2b0ce15e5404bc5009599e0291ee67847d6ee8bb20470cf886c102b5ae3e8002e8000b8003a80009ace194ed667368955799603651385233319c91e3e4b01867b9aeeccdb1609f80409201ecd257adb0f0c0a6ef673afe7ae5195c248094bf8ce98e2a1402c102fe4fa2232533f9f88201c0aed0bbbeccfab03c700fbf1407ad61f9d2378a01f1a4e17f709f5a595140ea6eec9d9db0408820807db7b68532f2bd294101cc649636e86b719e7238048d3bb692360f8dc01e4319476ff395a05df96077796a3becbb4c85f1b2402758fbb0d312eda81a35ab2d916cf6645e449034db1d9e97be8c4bd96380662251b69a5ad16bd03390b1635467cfadfea3806dca74b996dc2339004ffa9e24d98d4f20d23813e108ea4631dd2ec2c503917d2b0b1499d980aaf5abfef2db45ddd0c04aac82a34728017b72f960383fc5d6b31cd16e40466019897e256e5b21e48003f9aec52dc6f0c6c100b509c575331c0b24a3a5804c58f06a41083884fc024ffcaae8f53382dedc12a601758f32b185cb393c7ca1d826ad38bbce2806a1eb27af5c6e7aec03699c67e844e729a8c063a601f8d87e72ac06b2ea000e600022000de00019723454551c5913aa0a6581a88c5b42bd82dc3a8849009152ce73e5655e6fd4920292ba58a5e5d8b48cf1401edebaa8acb58e31e081499d8ad7e0d1b8f4fc0c723c372d5883789e28e00f17d2bee6751c813f00fdcf46388800f5836189a06b88a2946e0f37cf05324063b0ea63b88752f8238e07d07298e8a806a7bb00b49371f156405b1d80f134573af49f594150c0c16ec684db935fbaf8601f237ee07f55fc7d4a17340133809698651245c7b98541c7853e7942307c900c92e1c7ed007f13d8207d130467357b11d374302978d074cb26990e7a0715530ca56051ca75424b01d66e4fd59dba4c5f2180367e21e5e3e6a350060dcb2a64f6e5b40c38d298049493b5f989b5506028301417d0006d0000b0006b0000745350ac09b24c68e45c903d1dacb6b23c68ff1a181be3ee530d0a2e60b30c05b648fe46a626e5988601b79a72eba30d23324c70325949937b1d29eca8204085917599da9d5ebb140800338001d8000a8000280005800038000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30669197108) (instOfNatNat (nat_lit 30669197108))) (@OfNat.ofNat Nat (nat_lit 30683635828) (instOfNatNat (nat_lit 30683635828))) (@OfNat.ofNat Nat (nat_lit 336269292838055422012486713822414073156722103503145384290492765125648293989643486663376242868739627570464103184152619584907855831026774656071011946862031370397800969807701460516879158444288800541290380640023759369774834739985481096654237776150496632231502542168150058125870391579826021506813048293076377556200914887060895454273505298029041085616804650905392685372612073937993229095948351099254017859685783539469851351738315275074271450029828858651274489953402385150709374713557320904350565443443032577288156462801404107771525996548371869956610957997236190079187019706343696680567614399992907471077137710397870163846351747331482740580052797641188084834902033861671589445723453541192624015816491394137003292525913232628227148865419342575218638457623791610149278283915456250792665101637488089808366162485255275491246530185787700347663495512059124359894013576615407620071021659146073893417020407093180524774203457676309964215660674328222393669800604786213801610733926620683346849869708125750974429374081805894202059901099002669437910513018201439856474859124635288785443600195263761865585624961047016647179169438552333958726639039564858312830767997213857584605123992737221242542025369462069127129285180393463689012511355357496600710261797289200271177764577179938704462854298489594717432775664878997463779472297126352259726344724309472749009030120397913242045573309272079130169499854301450365506362564001511497904722919696629721755868736392244824510161417395669429566362499642020159034094708231589996738799161507521016022372807269648932469039385940583721206061846062285373288421928180876651031639123231951902876552129471069120590267133181851280977101900815030365811063598549167353714659925767975694054796126628624026180636743032385424976332114983716949419342760986880297872476287361140865237393334730877939296541457529028444746123964275666106279266232101440719599658918463065502764991775756973215920074368789989809663939427084793604219918528352363467571502832545292322730052875700001532022460682399135531217868923168984161450009076597470618495833289985045466232442454574035238167195391527156983286898326763666016721658060704342834673494872424312409995360904605027782130919736966143228092540859181124081977182549450996503825313191088467344738834321403025468358656007) (instOfNatNat (nat_lit 336269292838055422012486713822414073156722103503145384290492765125648293989643486663376242868739627570464103184152619584907855831026774656071011946862031370397800969807701460516879158444288800541290380640023759369774834739985481096654237776150496632231502542168150058125870391579826021506813048293076377556200914887060895454273505298029041085616804650905392685372612073937993229095948351099254017859685783539469851351738315275074271450029828858651274489953402385150709374713557320904350565443443032577288156462801404107771525996548371869956610957997236190079187019706343696680567614399992907471077137710397870163846351747331482740580052797641188084834902033861671589445723453541192624015816491394137003292525913232628227148865419342575218638457623791610149278283915456250792665101637488089808366162485255275491246530185787700347663495512059124359894013576615407620071021659146073893417020407093180524774203457676309964215660674328222393669800604786213801610733926620683346849869708125750974429374081805894202059901099002669437910513018201439856474859124635288785443600195263761865585624961047016647179169438552333958726639039564858312830767997213857584605123992737221242542025369462069127129285180393463689012511355357496600710261797289200271177764577179938704462854298489594717432775664878997463779472297126352259726344724309472749009030120397913242045573309272079130169499854301450365506362564001511497904722919696629721755868736392244824510161417395669429566362499642020159034094708231589996738799161507521016022372807269648932469039385940583721206061846062285373288421928180876651031639123231951902876552129471069120590267133181851280977101900815030365811063598549167353714659925767975694054796126628624026180636743032385424976332114983716949419342760986880297872476287361140865237393334730877939296541457529028444746123964275666106279266232101440719599658918463065502764991775756973215920074368789989809663939427084793604219918528352363467571502832545292322730052875700001532022460682399135531217868923168984161450009076597470618495833289985045466232442454574035238167195391527156983286898326763666016721658060704342834673494872424312409995360904605027782130919736966143228092540859181124081977182549450996503825313191088467344738834321403025468358656007)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece604_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece604_q852_oai
