-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece623_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:54.783485+00:00
-- url     : https://prove2.me/submissions/0f5f2d52-b724-4e8a-9715-a15acf0a8633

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
private theorem piece623_q852_oai : Chunk 33846590228 33928709304 :=
  certify 0x1fc84bdabeccb9b9b1e2819847832a8d12942ec0ec295e0e5cb465a5e81d08a5ddac631b3803c503a12b95645acb5a9e62381b18f7f5a26610325831c0ea127fb752a82ae496281c85ec92d71e4fb38871c020fc7bc8c36e44570a6481d0226dcafe6d545630c040606030101806645c71032457c8b431c0c66372baaa1d032691248100050ffff7e139b9b399d55e2a410285bbe46fa873fb99f80c2a37b906d7744f5bc5033a98bd1216953ccf5c258055d8b230622dcef8df1c0e32be28ffaa2ef027e0699876a26100495eb03240b6bcfa29dc4cfaaa698e0494cfaba7fbd400b46c700089307a664f07fcdf81c55eaa43b8cbc9660632c03e3c1b2529d63bb16a24810006cffff46e4f0d2cf40a912f2649029978623d399be2b72092036262d78a6812a61b040c92b58ae9eac16cd83796070b9a6a63cf0f0aa13140b312976ad9da20b1318e02a279a023cd27575544700c24df4c89170515a18a0194d128bd449611a853240ef2d5200de49b4d9058e0120c55bdf022bbc403140ccf07aaee48f6fda85e9602dfd57ffaf167fcef40dbb0f85794f4106a4859603d8f5c2e018b4491d70cb01018180c040604001c3ffffe6dfb93a301784ae1e3cb036b837ee22313c702c39203b5a54f50e8dbcc02fb2408003b8000ed67ef4b6093f52d63e9960580665f63aa1e756a430217fc98b6c1c04f37a0760bd68e5f77626e1ffcb006c49013dfadc32196181c2da2e514420bf930c50055cfec07e1491f1c4e38185234da9e441acbee84cd038181d116c847a8c92811d672c024819e9c4c4753fb29a4810007b0002d9c7ad8750103ccb0b1f2c0c0272adb5582c01d812960506d3c287f2efde00c0cb007bd6e834d57d075926381a766f710eddbc91b6f5cd02001020007682db4389959a82935f920770625b5c4ae84586c302b1cffe96f31f915f58a070303d5398de294ae886b18a065f24357159de47f563240800448002397e65a2839743b51f86049678eec5c233a3af34703737e04c8a8de81dd266581c4dcdbbec013d36edf1c08004780029ba800488961b639048996065f6c8619cad79f5a8d240e13143ca1838f271528e06856ab0108d2fb7cbe4cb0205c5216158ee82778865819ebbcac39b184e5c82b2c08004b8002f8004e80034800528003a7fff37ffe7800007ffff800007ffff800007ffff800007ffff800007ffff800007ffff800007ffff800007ffff800047ffff800137ffff3b810063a068552e8c9960724b30d8f5c315fbb0200065ffffc1de3381fdf319212c8a0113e1678d823d9bc45140a94acc5b11023b776017e3ef48b388315e151408001e7ffff800217ffff8002480021800198000a800027ffff8000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 33846590228) (instOfNatNat (nat_lit 33846590228))) (@OfNat.ofNat Nat (nat_lit 33928709304) (instOfNatNat (nat_lit 33928709304))) (@OfNat.ofNat Nat (nat_lit 1063634923226363177751543253248564127440718563043173491480657623860044096632439425784962998466350991155327597208876880055561998875315550395218382230855479311129295442862273544056384411992313749522044189458818843626275569037705264650820623051028982198031438653606890181275181211929153486555586956880982198130132260611863950595465163354465600191206262449205447712619202114093390303288936615731654498562688326608027042788821881898731109296595863636024453119970514472802350880883557858715844708151938469035906909988629975408294575527805403954603391775218064356690426555795940216542639147603251676016045668657933385595580768746437517960325135432705499525419031671425509785226241183520414886048011932364155161344813703196980390019177341306438337238800363094319946007959175750642031619850224238888153723840376759878339581382852476220977925140749497277424248363664203508129448024700539094258866968623602061119330362021802535014471185295905882939181440459143547292961137504639176574661680673764071087741084215022534497552547240588183035838288427094828509523731371911595830571411741031174255921378218937523198330527210617202940153526513901609255944574858128905693801672316978094350704334686344857177930728675380278378801426202282193142680347289681727518465495178091260596551311405438899968337604108438646164143414060089312099386791336960405437060226519429419390496124155004352418941817853078802657991974583741285711553992956221186720339313938803618669870401102408327998165105865028704160784694316179844147245966240424069492592150376612230161640678183967935870539158056524531379946435913816100281599543868319423054334772910014047737163061501118629311949396207616906851388405140752404968839051838923160330131833385824539641510463502665227496413724687558608097582712573613081482805326462339179561392925062977158380353572456074368616150934577270205409286708491300871464743101067988213588157175245951807627613526624649710103032888111668773432858495560351476339962754066737671129380013986462048737834088209367459361515384773099480290185819542771031812142085661586142120997295468654288001255945411147152782714704106885536302249534264657338179425400850237336226453936651480510693714482721148814825842150033110628924216094140157910559783811205505199811894222180431936718678894549454664696777167119753161809094166983632122784974888758547162377287556021261867318672327558305931276639341275358167048) (instOfNatNat (nat_lit 1063634923226363177751543253248564127440718563043173491480657623860044096632439425784962998466350991155327597208876880055561998875315550395218382230855479311129295442862273544056384411992313749522044189458818843626275569037705264650820623051028982198031438653606890181275181211929153486555586956880982198130132260611863950595465163354465600191206262449205447712619202114093390303288936615731654498562688326608027042788821881898731109296595863636024453119970514472802350880883557858715844708151938469035906909988629975408294575527805403954603391775218064356690426555795940216542639147603251676016045668657933385595580768746437517960325135432705499525419031671425509785226241183520414886048011932364155161344813703196980390019177341306438337238800363094319946007959175750642031619850224238888153723840376759878339581382852476220977925140749497277424248363664203508129448024700539094258866968623602061119330362021802535014471185295905882939181440459143547292961137504639176574661680673764071087741084215022534497552547240588183035838288427094828509523731371911595830571411741031174255921378218937523198330527210617202940153526513901609255944574858128905693801672316978094350704334686344857177930728675380278378801426202282193142680347289681727518465495178091260596551311405438899968337604108438646164143414060089312099386791336960405437060226519429419390496124155004352418941817853078802657991974583741285711553992956221186720339313938803618669870401102408327998165105865028704160784694316179844147245966240424069492592150376612230161640678183967935870539158056524531379946435913816100281599543868319423054334772910014047737163061501118629311949396207616906851388405140752404968839051838923160330131833385824539641510463502665227496413724687558608097582712573613081482805326462339179561392925062977158380353572456074368616150934577270205409286708491300871464743101067988213588157175245951807627613526624649710103032888111668773432858495560351476339962754066737671129380013986462048737834088209367459361515384773099480290185819542771031812142085661586142120997295468654288001255945411147152782714704106885536302249534264657338179425400850237336226453936651480510693714482721148814825842150033110628924216094140157910559783811205505199811894222180431936718678894549454664696777167119753161809094166983632122784974888758547162377287556021261867318672327558305931276639341275358167048)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece623_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece623_q852_oai
