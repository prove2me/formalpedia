-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece663_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:05.245081+00:00
-- url     : https://prove2.me/submissions/1e562ae0-6d7d-49ae-bbda-f1345dd70364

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
private theorem piece663_q852_oai : Chunk 37835504680 37859555112 :=
  certify 0xc0003bffff034a20ff6e793008da8cb0104fcfbcec8654d22c8a04e3015ae0c95e04d7ec703affe51cf67cc020ec6381957b0348d4c3555fcc503bce85b8348345630218049b1c51c652d896ec0d684c30e2663c60057f6681b191e0b8098d2f5afc081d4d2e8189cb91aef8e016f080ed122c7f86f400e82b1ed2eb476bb779e6805c937251280fb9cfb0c03cc77642ea066d8ea272dbae04725fdccf0fc21b6f200095ffffbd85ea99411d8e64d5c6581a0c4cf0ff2ef325d1ef2c03483e57684f9cf600de4804ec6ea8e0777cb6822c90373f918420d2090dc2e381b9a15531481fa446fc0e8ea6d788ecef4097e6e68034a60878e065876ec0d337aacfbfef26320ce4807a31dc8f50df96f3d03fc63fbae84df49782e380849e049c0c3f93cec02aae78e6a4235b6e040012bfffec2aa9eeebf5d7783feb240e0e178d2684ec658c0e480713205f16add3bb8bd1c08733895d68e54896986070109ab727290bc143af3409ca5c307a88348d77e0172f615e8e0a89ce4c0cb03dae5956bed46d14f4792073756410b1d1a89371140069745c6c1d4056e040012bfffe30fbd5daa325f335f98cb00bf8d22e169de9bd10192004c026e7d4b58496871401e74039a8fd5546360810004affff9796abeeab07910cc1f1c08c504ac2c613091a7c596074fa3f31143cd5dcca9cb00fbe15d232a1a4e62f79200a86407d9d1cbcddbbf2403b619fc4374d8e31318e0717764fcf6e1431af5140195e600e6645c698d6281fbe53c45431e6b4d54500de97a1da85ed2b4298a06ac7e4ca5b5cece0700cb0310645ec11eb487a16181af8dd16fdcc55999fd54d00bfaeca671390cc75fbe5819a626f9d7d85a94bd037ed62c5a013ef836b8a01557f358ac9f02b70200095fffefdba9ea7d483c803a7b92073ccb7e88c0b8256f40800257fffb28908971ce0f255c69b9603753b35bdfecc02941c7001a5959970b0bc9a76181f59f21442f6dc81b7c503106748cf607d90d7a0668a2fa745dc6cf06c303b8caeb8c4c248797d5e581e2602ff7383658c64100541feb063e30e0df8205b19be122011d5967040800267fffaeb3a543288d1e5a7e1b9601efb53ac2ffb85d796c703eb392fea33db8271db920741b497a1befded663140f6a3d72efbcbeacf60806ce0f50440694dcbd030099ecc94eb245fe6181fb72ba7989bd551530c0800267fffc7ffff7fff580003800018000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 37835504680) (instOfNatNat (nat_lit 37835504680))) (@OfNat.ofNat Nat (nat_lit 37859555112) (instOfNatNat (nat_lit 37859555112))) (@OfNat.ofNat Nat (nat_lit 213969953032386929232691586609996941131053787667534260786714385868403124701581351793925513726194360916410222302796846194572933336644628571896860796048580376670886145316168981487223067698309666586051402058129677573316132100393132053317235432568410565614478322889641278046426451588120412650542158646241969165851906576562181608994290486258202584594665859330834273190063717390867377617088997528734109269648927931619595386831789527096969743103736119800335916946770062956717531970655858643209600624278311069097378766600285529474205217862151570900854950063458451716269702354363515755008831444959665438826845058492003353562761802413696326997158360798519734463722756281741236344809643592127714803237978551590183149729808361321325116678973751028151619171491742001068319899189520104972770334358141644172476716910076021649061234927436247049605732785955664289690537645050240032274687992739281484964420228892867599293362413095692382078046156488282355274375194833180314535397825161841617758739354224647509466224110503596750630770738733229814186677277125565359146062217050226497958097486951693796299490074710872434211648489231116191741734125127127654284778125112432448489633845592590884583976011373419083664427452378805140310408841168697781462069001390675506772250536597783368163211721140578264009061166486879203899491212907511935934208769769961457905592426164422748403537147670299982982955173959179297213555330133899163973448570929140189058275541943900941505992247951615790518201313930614786275370358882818765616580950955434611952482569007830165577598021095715280586687501200314196398987969991297720665650737037637857125006627676982192882427260717559478136160738364857468943304533510549362950820574634302139457072935750742746376741643289705443297704932132294853017839211014567317750471888707073669592081542238805013680920700662033806448826018021027626769158690082965042382795372851756391064280280230943437355432757817931199655177713591338772255745172212716905328171234626985550349262268534609403198375550234548345408580735479126662473307927208016640679549695157136046457194661903222131473208084801311747864539413614126528435392030965769) (instOfNatNat (nat_lit 213969953032386929232691586609996941131053787667534260786714385868403124701581351793925513726194360916410222302796846194572933336644628571896860796048580376670886145316168981487223067698309666586051402058129677573316132100393132053317235432568410565614478322889641278046426451588120412650542158646241969165851906576562181608994290486258202584594665859330834273190063717390867377617088997528734109269648927931619595386831789527096969743103736119800335916946770062956717531970655858643209600624278311069097378766600285529474205217862151570900854950063458451716269702354363515755008831444959665438826845058492003353562761802413696326997158360798519734463722756281741236344809643592127714803237978551590183149729808361321325116678973751028151619171491742001068319899189520104972770334358141644172476716910076021649061234927436247049605732785955664289690537645050240032274687992739281484964420228892867599293362413095692382078046156488282355274375194833180314535397825161841617758739354224647509466224110503596750630770738733229814186677277125565359146062217050226497958097486951693796299490074710872434211648489231116191741734125127127654284778125112432448489633845592590884583976011373419083664427452378805140310408841168697781462069001390675506772250536597783368163211721140578264009061166486879203899491212907511935934208769769961457905592426164422748403537147670299982982955173959179297213555330133899163973448570929140189058275541943900941505992247951615790518201313930614786275370358882818765616580950955434611952482569007830165577598021095715280586687501200314196398987969991297720665650737037637857125006627676982192882427260717559478136160738364857468943304533510549362950820574634302139457072935750742746376741643289705443297704932132294853017839211014567317750471888707073669592081542238805013680920700662033806448826018021027626769158690082965042382795372851756391064280280230943437355432757817931199655177713591338772255745172212716905328171234626985550349262268534609403198375550234548345408580735479126662473307927208016640679549695157136046457194661903222131473208084801311747864539413614126528435392030965769)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece663_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece663_q852_oai
