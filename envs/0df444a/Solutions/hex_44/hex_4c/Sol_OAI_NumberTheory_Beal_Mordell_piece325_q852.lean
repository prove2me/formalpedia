-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece325_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:37.880056+00:00
-- url     : https://prove2.me/submissions/88eb5948-9b52-4992-82b3-7186bd9ad890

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
private theorem piece325_q852_oai : Chunk 11421345704 11431265928 :=
  certify 0xd2f8f93a7719b0c623e4b02d1561a9e5f56151b5be5813a6208bdfe6802f88cb4d02003960035acd29221372204aeeb9920464a1508af1109eb1334b02fa30c0aabd9b4b561365816212407e3c415e541b1c0a3d8c813bc246871c564817eb3c107ed68fc2c4c502c0a05822d21b6b12bc92c77cb024786ba6ae8fb6c87ce381795d23593a860ef006c900f713276b87303b7b78a04008dc00714f5833bdcb06d49ed674b02c6be4c2d4b7a62b53365810d68d2be6deb617bbc5032cdb3f06003dba77a01403e34ee979a58ef4089d505cc3d525be38b8e045a45956ac7bd3cd4ec70200492003b63754b406b1b1cee3e89200ee100bcb4f00bfef17240e42e7c787fe1a7c54619605b8dd8921eca7847a647029b09c79a66fba7a7ae38186fba67d4373857bd02c0a057b569e30e85cb14a43240ad38bc225ae1b82d64d96065353d3733c2b397da64b02fcb76e79dc221630a9d9a040096c007c53721b0557016b922c5240b3fd63fadc0b6ca4208160b643a078e30559791c0a16a1b14ed2d3b2b3a9e68120c65334fdb665c01bd2c08013780104ab1ec670938b0a3ca7ee6814257a974f685e8c2c464d038ba0c22d251082825792071c29e57293b74d467140c7febfd6bd515f5ed228066468f442247c60d70c0688516db3d15d40de8153b999e97de8623a46c902ff2e83a19d18e82ffea581002830021f765f37c4ea97b10baac9020a75144bb76500fce29204373280284acc4178bc70252e926d4dc86acef87b9a0400a54008d51e1906cc76217828dccb03134e0dbd4b27cf7204c522a875c0a6e0549c7006575d0275cb5e473a1813fc9dd36c1c5f1b570c0bbfb768a1f574c29476481827a2e28ecaeb31a431c0801548012695e2d57d7582fb39f6c6681bd196249afb2f65dd91c072883aef3cbf5592978e0529540b20e8d94c58ea73409daf23b09e3e808844e960400afc00995ae1d7f69b9f9dd55f14093d6dcc6fe984314c5d96050b5b1c169084445f040b823b22876fb4bef4d39605e2951fdd8d02955d3140d7fef4836f82678ef579605ffcdd08d7ecc713837240b3d6c15abdd4df20018e0400b4c009e999a53e85dd50030919240b6dd44c79780e17e198e6815c91522c49747b0d6fc902aa3aaac958b1fb28636581195f46d66d78cfe52b92c08017480149ca69b38cda62801e738e048096daccafe2edebf02c7b304361c01d7d8f0e5819bff50a9df9f13108f1c0aea2a798fa75987fbe8e067615b56eed9ace0ab32408017e8015b7ffda7ffcd80002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11421345704) (instOfNatNat (nat_lit 11421345704))) (@OfNat.ofNat Nat (nat_lit 11431265928) (instOfNatNat (nat_lit 11431265928))) (@OfNat.ofNat Nat (nat_lit 36187103255232386318071888130516998398430395765684741110432030565882117882005208444931648639040170807848436035091131017463463007775814741111412489650910985060233525761362133528141039014509931185348694048021405866093919215070975869787332764468731933757942582889743100791694211430897842514222344913285410672341113826883921008941347445948196055906438542883698008757459442916584682790068664482275510873318119749389250044678019433494651061720551108038747627680822354954879922404692844520710120403959546068528487837666993841801616455014111983056531822797609924295126162043420276881114677930682400278737007143554918546986918282156751271534800459149817117241426925093030478139098743289223001399608095655086345799357911758678563048509528505962108537213978371407935506684788002373741234583637886260586843490041829326018587662618706020714118740389433651480183962897971368639643611807237632062987802703478867628603923006359911409948795726784547108564192899341192608888579501214310984063194695344809455438362034957005155184509637361267229385340823119210765742577984509529087028605404822789371302306013409597170292830074159046241077528331904274243259704774647430037057662837686549269779418280311448717202645474071735300011331872984994362803742633539760550312893740123086879842074346630755895761419281826844086919378969844264058441293780255535720829130698044888552771577098123099464249812354353602693899961399732746326353931590007390884184320498592514240494175999001291583614476904207092519832323387712773564234743204147137182767944590627032801278825239053464615173589804779755135445034740038985985511438371670440471837022603518009951117153399359454697216479333628051570667218956863837848033698549229113663328623842169301988445920345382045106251033042663053325202108602354646205382632493245077035301511850494955929709776830653248504268353231440133112005214340660221789800828742287186930226286556236302346194584941308632030306025644779738012297187240448488165408492190953070742769963203755341944260119279302808323761158532753044917465381018532512127055182171587374522441793686547470997439917210612359213213913587803707429942927671160430535569634838772007427754303231091889302682225910738285081805401372925857760934030697803991361875041657376203079682) (instOfNatNat (nat_lit 36187103255232386318071888130516998398430395765684741110432030565882117882005208444931648639040170807848436035091131017463463007775814741111412489650910985060233525761362133528141039014509931185348694048021405866093919215070975869787332764468731933757942582889743100791694211430897842514222344913285410672341113826883921008941347445948196055906438542883698008757459442916584682790068664482275510873318119749389250044678019433494651061720551108038747627680822354954879922404692844520710120403959546068528487837666993841801616455014111983056531822797609924295126162043420276881114677930682400278737007143554918546986918282156751271534800459149817117241426925093030478139098743289223001399608095655086345799357911758678563048509528505962108537213978371407935506684788002373741234583637886260586843490041829326018587662618706020714118740389433651480183962897971368639643611807237632062987802703478867628603923006359911409948795726784547108564192899341192608888579501214310984063194695344809455438362034957005155184509637361267229385340823119210765742577984509529087028605404822789371302306013409597170292830074159046241077528331904274243259704774647430037057662837686549269779418280311448717202645474071735300011331872984994362803742633539760550312893740123086879842074346630755895761419281826844086919378969844264058441293780255535720829130698044888552771577098123099464249812354353602693899961399732746326353931590007390884184320498592514240494175999001291583614476904207092519832323387712773564234743204147137182767944590627032801278825239053464615173589804779755135445034740038985985511438371670440471837022603518009951117153399359454697216479333628051570667218956863837848033698549229113663328623842169301988445920345382045106251033042663053325202108602354646205382632493245077035301511850494955929709776830653248504268353231440133112005214340660221789800828742287186930226286556236302346194584941308632030306025644779738012297187240448488165408492190953070742769963203755341944260119279302808323761158532753044917465381018532512127055182171587374522441793686547470997439917210612359213213913587803707429942927671160430535569634838772007427754303231091889302682225910738285081805401372925857760934030697803991361875041657376203079682)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece325_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece325_q852_oai
