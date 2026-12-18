-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece488_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:15.706419+00:00
-- url     : https://prove2.me/submissions/38bcc0a8-29d6-4574-9c6a-8f4b55709a3f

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
private theorem piece488_q852_oai : Chunk 22561445372 22568559104 :=
  certify 0x1394b78f6bde3a9a1e5e480c8ca646fcd71c93852b2c0e4fed1a448b73507e079601f5bd27832313cb700d4cfaad4f50f43478204bb3574027cea6c3704050606134a755bb7dc6b6f141806cb401d449928cbb50605600b1f89ebfcc3c5060747990e3370eb32506075f7d5ca740a3350606d207a150faaaca00045ffffe00105fffff0e44a6e7422993217ae580f21d8c62e31cb90f64501813a601f77e5f804439206f2a2a17ac35152c554703d313b63ba6947a28a1818079ca7a7e01d839031c1fcb6f8c721bca28a039b630f18097b824f405ef44cdb7ab0e20de860512a5392304aeb4164302508b6017503120328204ebdc69f648116ce4029d2ad510033dd3982f9605a35074b62838a2e40c9283ddf11203300c88e054043a19d257d0d40f7d653457d2075c36628068261b4e9c69fb501a0aa3e6784cb5c8282012686d9c2bcc7036e910a35700e792982944547671eede18ae8c3c28557363240a2b11c6ffdc247f9e801faed5bef1d2fb129cbc94c08bad91fa18cb565e0f85b3bbb7dd1eeb59140e21ede4c3ab5b91c8076627163f5fc3b2dde4903a4c314edda956e257e8efae09fa47ee9f2c0e2cc19d74567c4857e05d560d65ea9400c9ea90f3129981e472e6806736323d3170bb33594175d41f15e4ba86038e9e6f1c612ef3b3f00c569314195add3a301446aa06019204fa3bf9136f07f03436ef7029d74cfa5801683f9f720d4f4859d5e9bdb19f48207dbc6b44a526b600105fffffa045ce8e2c4ff1185638092e54a8b282d409c9c50299958c8cc0669166a8a03865103b6b4a7e461040c71be6053203b3f0e2280788823e4abc5706e1c500ded415f2680ecfa8229201c5d5cb8718ae6b1c87240c7252b95212af9efc7b9601730d842f1b63b30231593c8c6907ebb7a07ebc13b62e78b25ef40299e0976588c01351f6481b78fd9dd4b2858822912c0f0f61a032af74b03fce481dfa8345e122cfdcbd0330ea5b5b156593408207020b6cbc9d1304b3f00ebf34eb028b161fc4ab07aa01b2f9791966664d3b2650c1121bb00b33323c02a800c55ff24d4c4a6dbb149893c720d336ae43fc96a81923b84717ca148b8ec08396b7eed0f792e22381a1812a157a68bb20cbfb6842a4f062da78e04b7de337f9f2ad090dc6c438835b0b12de581c30c3e35bea8bb1800417ffff8004180033800027fffc800017ffff8000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22561445372) (instOfNatNat (nat_lit 22561445372))) (@OfNat.ofNat Nat (nat_lit 22568559104) (instOfNatNat (nat_lit 22568559104))) (@OfNat.ofNat Nat (nat_lit 1128140212934439709386117477195298399787419712562713709176716810072504945026602992020836132634917910285399155209927603238425233703672106756575024087343794211735887235449045071226067625714585956123247733445142832170620363481634658109372288182848525516670001172049188763713001086680045161967920985216657609526081296579162061846993483445658673056398307642614770196267357336026946882129607266312933732931433750267591167371546045046213982043315350860557226820604085743303739161543269688391636955182505960425877961883777244686940704329494700217343488050811086789534626111470796411751604507090374899333165764662694344225366739454824610015720714393633319746226441102189881605157200527092841546552830330500063170924406695247473701787860990398540740290685475619151200397525218867155298385484936954038319082182459245323983514550825149072672213931595004225633900262705709384163837105008006166783925944043956262538657125533732702211512574109047779510639326232299969702919712179678694635384939695042369031131019260169910903028048580488105124211606075360662656071823604778337215115352951656325629696359372662594880106107234211504314715466789710970204147561973893550594662488567051164880950928658523142610727327751654525784029901250600961158750383169000347544713155326923576490348108534570760889341912238426495467468556498158002713964558422510015087282480733963191908350887927016545352394755734340374001915142376760858018068419664825378160524777143960973763310707121354558738901174006870400024869775704929606183886449828440836340795132080979099412026431106450621147206578185344462078840900267723109177907829866246366602007438832282047058385726852942881485332631862216321682634036575590678742020369606870423888692027190454479442482205644477790031103026001846095970611389245654194692003205161120778273103058961203959728789145336763031528426002802184992940997879806193299003877338735575234755481777857958374229660921631392992336125220311597540484175238703808577525117237703584111853821032694914457072834981218931562474130262314222112733009534279987614497661293938577814646007839153484351895576496287321233844338693) (instOfNatNat (nat_lit 1128140212934439709386117477195298399787419712562713709176716810072504945026602992020836132634917910285399155209927603238425233703672106756575024087343794211735887235449045071226067625714585956123247733445142832170620363481634658109372288182848525516670001172049188763713001086680045161967920985216657609526081296579162061846993483445658673056398307642614770196267357336026946882129607266312933732931433750267591167371546045046213982043315350860557226820604085743303739161543269688391636955182505960425877961883777244686940704329494700217343488050811086789534626111470796411751604507090374899333165764662694344225366739454824610015720714393633319746226441102189881605157200527092841546552830330500063170924406695247473701787860990398540740290685475619151200397525218867155298385484936954038319082182459245323983514550825149072672213931595004225633900262705709384163837105008006166783925944043956262538657125533732702211512574109047779510639326232299969702919712179678694635384939695042369031131019260169910903028048580488105124211606075360662656071823604778337215115352951656325629696359372662594880106107234211504314715466789710970204147561973893550594662488567051164880950928658523142610727327751654525784029901250600961158750383169000347544713155326923576490348108534570760889341912238426495467468556498158002713964558422510015087282480733963191908350887927016545352394755734340374001915142376760858018068419664825378160524777143960973763310707121354558738901174006870400024869775704929606183886449828440836340795132080979099412026431106450621147206578185344462078840900267723109177907829866246366602007438832282047058385726852942881485332631862216321682634036575590678742020369606870423888692027190454479442482205644477790031103026001846095970611389245654194692003205161120778273103058961203959728789145336763031528426002802184992940997879806193299003877338735575234755481777857958374229660921631392992336125220311597540484175238703808577525117237703584111853821032694914457072834981218931562474130262314222112733009534279987614497661293938577814646007839153484351895576496287321233844338693)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece488_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece488_q852_oai
