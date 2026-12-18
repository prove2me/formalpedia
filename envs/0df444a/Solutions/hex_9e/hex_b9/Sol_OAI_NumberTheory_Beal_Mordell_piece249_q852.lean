-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece249_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:35.742634+00:00
-- url     : https://prove2.me/submissions/3d8704b3-594a-4c9e-a0af-caa4d4a02cbd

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
private theorem piece249_q852_oai : Chunk 7570350888 7570953724 :=
  certify 0x1358a0e5a14e60bee868e01addc35b8c277e1024da353002955ca4a78659cd59503ec70bb00227040034548dfae1552cd4d8ffa6027889397f306e0b3afea1f3f9d1a7a09179218022feeef76a67aafedcd7595c0d8485c7cc7bdd1c75f329eedc741d3fcd32a01340c314ab3fba3db242208035299d3ff32abdfe09675100c872f68f630e61a15f5773d64a5ee94f4034a908a62262ab960bb1daa805090a8f230d1334ff365189350b08818b6180025283c603b1215b6bb0e059005528b0c48dd61771ec000c3ffffb50fab2039c3d399654cb0263373ee9ac0835f126e580a0492fc40c19ed42b3b2c072f01fa1ad859a2d19c668103159a7f6ca37e5670b2c07cd0cd19773ae61424ae680076c671782655296eb1c09bd55407b5fe18d00fe480bdc842716f4c5f886e32c0b02595689cf12523dce480b616d3015c185b4bb232c0ea3471d749b42605238e02c4e2e825e90c071eb14030b5dfb55bc210a6e86046b4345daeb908424ab240c5d5a572a9082cb2d628151edd4c5caa740b6fc0809e9d60de1b29803c648163e91ecb819ef7d9c1011132577970b60574c2380ab136af4cd425557f0c06b93f66878515c44558e03016cb235e57bc73fbc70285f9b7dd4aa35f0898a01c9a94599e2320a1171408d64f78a7a05027c78603fba01fa09e2d86bbf140756a69bc5bd9e2e87e28196a71e5f285865f0c1008bba8ff1a08c27ede180dd9aa64ce581426870c0626e850eaee3b764f8601552db807a6992d7bf03136af25af5d1fbb5f80707f09c3fefd7c04c101194b8033ad960d7203535fd586382591fbf00f559ea6bf83aebb5f819ec1016a442c506bd01b9ac74262ee128b966e581958ac9da62ddebeafc01068767350fc4474e2e480efee27a5b275ea32fc06e08fe63e3a24ac9e81fd2e8b66f92343b9002c0a31b36cb7905d81025a1bfc675b203903614fe90a462675fdd8a01dbc4b182936032e402b4289e839c6dc34ba28159dbe2dd7c22d08ec083d30b1c00bd1a6e00b90e08cacb899c94d23453037a6cad051e03cb71e8b7e2438af26e8116a7c5d76405285a45f1add5d6de8b8731d97f8e6c27bcb534018d61fa561762177e1bfeaa80cecccd3894f954dbd638418b1c559f6339cf6681bb2dbcf182ce040bd000d3abd080a71e2709522c2b806e91aee6c279f34f460cadaedf79cb03d88a581ad5679efa07c3a9cfc03e1a992e7a9656e0995208ae01dba82f1410649b6e8f2a77de3b5c606a0d592012c35673c897f9bf56c0735405380717b5b54c65d612dd96ed4562b3d88d2403e325c9aa2eb0a9a2f926aa8172f4a3f70a1ab0ea610b6876a74b7775663801b075ecf0ec4922ab6c474c05eff2768a34e665befe854a678d0babbb007548459ca5ba8cbec6de780dacc4bc40c098cb6b105ae58b7beff5d2d266805a77a4b086b89a3cb0c011d225c8b699a62922900b7b60419a758ffeaa146e3f0ff3f00c29b5aa2dfd52e880e198074bcda2ce0bc450611b1bb90785c2580345b49803c1e002bd00d72902be8cd028da8b967ab80ac392f3fa95abbd36fb18187b9fccf227db2881746d11e4090abb4f1307b04a6e215c6a9648057fdff9fb7c71549c100cb43c7ab8d34f8babc74a9803b1eb2c0296ab612ec104588d02939b7a4801a55ba47723c5143d00d44ffc7e90b05b4f1ec67806918d5dc256ab4800c08000a8000880005800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7570350888) (instOfNatNat (nat_lit 7570350888))) (@OfNat.ofNat Nat (nat_lit 7570953724) (instOfNatNat (nat_lit 7570953724))) (@OfNat.ofNat Nat (nat_lit 70891309661518969911170025669153619268029548669046778170247367362971878665023088601808008797171579422062391468936741006711061351205753806731503648174383363580048385523047628052686828411396717169596324167035204159525383477841636827995419855287217305031689997682065861665365924408685168165462409398514440691348374730884822771175873555458610691623678276335218242346261539117667421114768306191564811458635651941775274164963710227207560402084931599685978606449259857611288383565157288531209960897839646137809748047997973418883984422657815012524093478699750137471715420438434475376394510078296528447323919754832792625562823543958075312252210534088086710604951392519954392410979163107466882634803442329099101242294100726594580649911698442323072555377562053011637388966729593367157178187811931164107646959584127510123718144722159192710746135152928441328011240667574111716690419163671650401363103267976405179641425211171356109397588506943681673050307262102406407267723374415408608309840690524563005953957180564359529273469852463968449909559599333076684010356684342809651936967404216546806227276277630108135216103617577793263575647548189215570221198843367802094786841492680387148273254426693227014145223829482431666915729298655076809214804483252698015207912496500313259452368760676795181473719471841446471235351762501902035905182322989395647133554199532097414784422577209945926267939215872772524068740881872511570416069192869247871700079401373934900628639830865691766632842792196753204883266005989436389089782016247835192297686195510729019556526519106385276861255761693064971169094033399560209729210617558265519252666680792280076039437027044359700998862650352995807733622426295642351957080064987003822899774863250024297227488976107036859956853616481671436896037434910895587391281232881002697411821472087925626216336957961755846869860810455160613730767117821304700998624573113055610311726597727630103476323115706963146477996918471726240344393502683738213266251224944713690131009213568514399593356646341608800342669619923175931105285856141491718972938771979190468104595233251216534689679970577725624034383809969944142427091170522373871553069091664218401254729945282487194550676880252180570987445476261247969659889353528774680137848451445168453135247016362585975911030322139550696656202379955570409338374301155679758117436740668913666793527636483466056290649902278523171172829179180839226231122941098360850987025687734588552961657778859712180810313683854720201744785325911432304751124105269760683910707595340671683098691951772154623902145676079915392864360024451883141300759013510795156006795581669304868630045521359502584470891662143196485353931382056060485053061168164092135667202878136047817424629920244771043146941153751825253317769725084346453996466777047279801143319876284044488838834961070984390129641404486881351285001630373607903803036411831462846890706515856600705638079510242092352722553261542664436945509963441148558880328763293287013171739973003808039174522584825079529473) (instOfNatNat (nat_lit 70891309661518969911170025669153619268029548669046778170247367362971878665023088601808008797171579422062391468936741006711061351205753806731503648174383363580048385523047628052686828411396717169596324167035204159525383477841636827995419855287217305031689997682065861665365924408685168165462409398514440691348374730884822771175873555458610691623678276335218242346261539117667421114768306191564811458635651941775274164963710227207560402084931599685978606449259857611288383565157288531209960897839646137809748047997973418883984422657815012524093478699750137471715420438434475376394510078296528447323919754832792625562823543958075312252210534088086710604951392519954392410979163107466882634803442329099101242294100726594580649911698442323072555377562053011637388966729593367157178187811931164107646959584127510123718144722159192710746135152928441328011240667574111716690419163671650401363103267976405179641425211171356109397588506943681673050307262102406407267723374415408608309840690524563005953957180564359529273469852463968449909559599333076684010356684342809651936967404216546806227276277630108135216103617577793263575647548189215570221198843367802094786841492680387148273254426693227014145223829482431666915729298655076809214804483252698015207912496500313259452368760676795181473719471841446471235351762501902035905182322989395647133554199532097414784422577209945926267939215872772524068740881872511570416069192869247871700079401373934900628639830865691766632842792196753204883266005989436389089782016247835192297686195510729019556526519106385276861255761693064971169094033399560209729210617558265519252666680792280076039437027044359700998862650352995807733622426295642351957080064987003822899774863250024297227488976107036859956853616481671436896037434910895587391281232881002697411821472087925626216336957961755846869860810455160613730767117821304700998624573113055610311726597727630103476323115706963146477996918471726240344393502683738213266251224944713690131009213568514399593356646341608800342669619923175931105285856141491718972938771979190468104595233251216534689679970577725624034383809969944142427091170522373871553069091664218401254729945282487194550676880252180570987445476261247969659889353528774680137848451445168453135247016362585975911030322139550696656202379955570409338374301155679758117436740668913666793527636483466056290649902278523171172829179180839226231122941098360850987025687734588552961657778859712180810313683854720201744785325911432304751124105269760683910707595340671683098691951772154623902145676079915392864360024451883141300759013510795156006795581669304868630045521359502584470891662143196485353931382056060485053061168164092135667202878136047817424629920244771043146941153751825253317769725084346453996466777047279801143319876284044488838834961070984390129641404486881351285001630373607903803036411831462846890706515856600705638079510242092352722553261542664436945509963441148558880328763293287013171739973003808039174522584825079529473)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece249_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece249_q852_oai
