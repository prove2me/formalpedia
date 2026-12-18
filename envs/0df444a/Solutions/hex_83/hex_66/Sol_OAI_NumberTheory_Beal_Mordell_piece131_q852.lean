-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece131_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:19.969488+00:00
-- url     : https://prove2.me/submissions/50aaa81a-9265-40fc-a5f1-402be1c6f529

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
private theorem piece131_q852_oai : Chunk 3808783388 3809071972 :=
  certify 0xb4a4b955072f447d86f240af2edb609fe0fc03189960588e1a427dc21de07cecb03d62fb6a3c21c952bc6381d71d79c8ee671578e4502b600e8d9fd5b839aa1806ef4e4a1cc786222dc502623af8e91f491ad00992056c928495eaeeb4dfd140edad96113f9b03b8b86045d3660d04a62ad890c702272757bcd5489929a8a00b0f544dd7eadbfabf029a667ce7de6d92b5a8a048f5bd707f4a718ca4302e0a0338c5b3cce37a03e21824443fda8e928d53405d747605f128aa367e0528d598291e179e574a534075868d9fa62d7b1bd0e4808dfb631ec8a5bfaec0b108f33b9fd1dca2218e011e2fc5199556d8aaf4702a95a761d1e9d7787a044f05ec01cdd768f6a470243f2a6e24f3bce25f8123111b3fbb47ff7e454901ce206d17b818191a6180d30bd8afee79b4b50224fd5037497b02d816a35b7911801a690462ec37bff2c09d741956b2f3411038603753b13b2b6c75ed9adcb4409aef443c3d08331c7942a5254c1e648330b552c0abaa0d6c6ccfb2de60815b1c0b859b822a1b21fcd0272e2002bd3b5c0b748a033d3ef74c3ef8c458619cf540bb8a97d7ab3a16dc7ae59b9664986d8ec3d9c9023b7e45237155619d6f4db6a96e407845c3027cce80de50000eb7a05109dfac273e24804bfeb7576ff2d023cfec7bc5403b3b7a8cbccecf5335968505d3026bdedb22dad661bce9059bfe39f3cdfcde1340bdb27197c556f3807e053c1703f71d9f05d3cdbcf024cee6e69c05c59a228a010cedbc910608053b040a20dd7b18287a4edc2eafe16ea26e8d30276c3beb085706ec6f6caf018c6d3d53cc1ae6ac814bd2ccd6320322aebe9917de649443126914e480f99867bce261973902bb3f74823c2d0d3383920646d2a8b1eddbc66a5f240a53c80d6ea45d6af7e0529e406b7522eb57bf030c018dbc5ac00642626581c572d1d667550a23d020101cfa997a445c8218108c1815a5b081c1478ccd025611190b1e3d767a4af9a05a70d5383a7d5e5c7040b0cb56fa8d4458949fc6681efa66309f0ef216ec0edec6d2db918795c81b0e3d7fef008b49afc09202eab07286464ba860631f1f38b5362d21cc30297c427a3fe6bf284a18104d5782960fef7f5f0c08e5ebf8f333829b7605e4685609d553b580c301beca72aedff3db1418a00989a4960855c1f28c303d3fa1a5cc33e1d28e18198d71779d0b483aa04503407da16cc9269d6148a04ed32850f5b14260ac3021e7465652b6ba3a60e381637e78ccb4d499377b1c031e2c88491277ae85e280d8a40d837371e5112b1c079d6d693a845f8cf6b8e0356310374fd98ea23b47014ac7131bec52c370da3811ac1fee7b499e6a2a31c0738fbc460416238f6c64810c28d9091217ceb3331c07c57fee77b0ac585768e02679347a6f072ad3b94702006e1fffff325d053391dc120697a58133e2f353f522a4d7551c0801dd801cd7ffe77ffe4800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3808783388) (instOfNatNat (nat_lit 3808783388))) (@OfNat.ofNat Nat (nat_lit 3809071972) (instOfNatNat (nat_lit 3809071972))) (@OfNat.ofNat Nat (nat_lit 1425954318266075496852451589539661223260298873820329027680527368851831633377523804657347039234741778895662189724372883677960771596303481161629497248384996407991232406245801850719769187831336976855537436842022127179558615473679576475573876870069330412747138963779306650834444137771035081850972167297893949707397382386276579353733691840221276854839658083480504243476232628244959672439375268727010811319281963649305525358187584854036785526726651422847014300416272668428416417466047724933363889164489119040556753521111742438998074107655683064354798667592161788807536653510141768701001257364583987662526386629590960499205955613523165820634637660124746568044410147648542277101216747180205449501278877873861193985519161683749230373682851721891762156945685082909310728555824769457996660458680359279693855519562459852579744935538987205153865497609702806606214836540568428291746336997992261939461949090259675173958189596214835859085228487563790043508407900262738204922615524759121303078066174835069942806515812077192894203491057404026772091610837999499165209561480495916284721565649383381016119008058545922252448697835761135857715789654611599190366588568472861799072794290147673437908774401534576231821507943497657618521011603307425173513385746311647523638736958394747385447757963611749143790289606168433690706662746218553034119425812986443342052027688849707154098779716163966022227099118833409249360213983237689940484430058385548710294378359917797453954220636284185580720568775056195267681074788863326483335858175425885159927113152333617481366123650885849174552094291002695545790997219666756035132819634820542976745870000574927069819395714457033813767669164987758998058195437304256768757071368177325856576228862415393494209547804928733458303620569470911836204928945079097779021561366255132575712922394951993795389239564105691283725462847665115601864778742214965927669868403030336439832896175149565168760101271597962558414281625064674744355008713778590714131557298307025024042332073032031479097503402812902681353927228392865728554181635357963964027605236062096994115118266285966215275406101547781052310466416701116816040510224005629048010761603087174594102399611238540411668026148379252229490697687724410469031925990140713336492727403955608407520340820993338023198165517076028071888674232579887447485523164598481398885365410815749393497529350879343788424662872390245317303432646167244959135339107602376935390685047112276349709317767833129395806007662084235818841733586861372578652115397343072950269686870807921927139073036582554746356485429045584342810624) (instOfNatNat (nat_lit 1425954318266075496852451589539661223260298873820329027680527368851831633377523804657347039234741778895662189724372883677960771596303481161629497248384996407991232406245801850719769187831336976855537436842022127179558615473679576475573876870069330412747138963779306650834444137771035081850972167297893949707397382386276579353733691840221276854839658083480504243476232628244959672439375268727010811319281963649305525358187584854036785526726651422847014300416272668428416417466047724933363889164489119040556753521111742438998074107655683064354798667592161788807536653510141768701001257364583987662526386629590960499205955613523165820634637660124746568044410147648542277101216747180205449501278877873861193985519161683749230373682851721891762156945685082909310728555824769457996660458680359279693855519562459852579744935538987205153865497609702806606214836540568428291746336997992261939461949090259675173958189596214835859085228487563790043508407900262738204922615524759121303078066174835069942806515812077192894203491057404026772091610837999499165209561480495916284721565649383381016119008058545922252448697835761135857715789654611599190366588568472861799072794290147673437908774401534576231821507943497657618521011603307425173513385746311647523638736958394747385447757963611749143790289606168433690706662746218553034119425812986443342052027688849707154098779716163966022227099118833409249360213983237689940484430058385548710294378359917797453954220636284185580720568775056195267681074788863326483335858175425885159927113152333617481366123650885849174552094291002695545790997219666756035132819634820542976745870000574927069819395714457033813767669164987758998058195437304256768757071368177325856576228862415393494209547804928733458303620569470911836204928945079097779021561366255132575712922394951993795389239564105691283725462847665115601864778742214965927669868403030336439832896175149565168760101271597962558414281625064674744355008713778590714131557298307025024042332073032031479097503402812902681353927228392865728554181635357963964027605236062096994115118266285966215275406101547781052310466416701116816040510224005629048010761603087174594102399611238540411668026148379252229490697687724410469031925990140713336492727403955608407520340820993338023198165517076028071888674232579887447485523164598481398885365410815749393497529350879343788424662872390245317303432646167244959135339107602376935390685047112276349709317767833129395806007662084235818841733586861372578652115397343072950269686870807921927139073036582554746356485429045584342810624)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece131_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece131_q852_oai
