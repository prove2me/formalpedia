-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece854_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:54:41.904745+00:00
-- url     : https://prove2.me/submissions/43b68a32-08de-459e-8bd2-16841c79feb9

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
private theorem piece854_q852_oai : Chunk 68720672416 68807077536 :=
  certify 0x43de669e3462dc2fd319200eea60819508ed8e35d2403187ab644a5ad57cb8e481db88009b412730f2bbc90347a6794def5a21b804602dea060c6d75f611c0024dadd0944b36332a8e00602274793690a0e531408001d8000be05601324c2074cbf1a4805a8e156b34fb7539d2c9001e4c8d09edbbce062181376a934fce9688cfc1020007e0002811fb51151770219f2325808ef8e64f7a58254be549004265cdf953e5cdab8a381d45f8bd12009bf2c711c0d5f3ae10b46b3c198d8e061ca4f9a102569c0f1140ac7924c2e0791c8c28607745a85ca59f968bb00d2a78826152326b1f8a04000f4000471089ca03d5eb7248f7240190ab6702b60438f7e2801ccfacf4abd92175a11c01726b5329b1402b3832481e0f56ac57deb6a23d02000760001ced38468bc6722a0ed5e5814ab667723c4f61fcc14900ca89314796ddd2fc46380479cd75d2aca8bf308f2c021ea8aae9040ea1e208076e1624a68da59d72492c018b9a7b4b43e4b52868e01942d7e729dc563f8cc703b81331886e0a5de7a01e4a45f9f1ed10b63514088f9beef36b143e9e81cd92617b843d404550c08001c800061d846d52040ad85c038e00e1cc66d647e7147e27cb00e1aad33fc0f8f9203238189fc88ffa7738030fc08001b800041a5a7b7b3d1e274d5689601f8e2909e416024bb5eb34014d912814d3935f615a4804edfb4c9b47018cabe49030c8615975489ed37a180629463d185aae061410029768e23c56161028201fd88bcb28ef1984f84702000660000f6cd8d8015e1659ee5a38042727e48d46dd1d059490352c4b0525b7e3504618100031000047ea40e0d3069d9ee654902fce8c40cc108852228a00f20934769c8785ddc3035e3ca82163a6aa60ff9201642c4b52c83211331d240e771485cfa60013242281181ea95ddcf0e8c2fc0310d4dd498837327a0810002f00000a8401ce3392d48efdc500fc3f887726397a6098a04000abffff9e5f67f70a80c8cb69470356e1943dc5f5ccec1a381080f9b1669e1a9dcd4500974c900490bdf83edc25805eafb12d224a53d62b1c09532c29ed97408d21e8e01cd8e2be194411dbb247007b498a89994a2c4d48a03b51a8541f6164143c30200051ffffa672e5c8d34226683c63803f8bd3faa076dd5f82c901056ce54f4a5a687df8100026ffff9de9d279a3217c566304900c42c3f170212445a73920194bec872a794335d594b008472cb35f142646012381d612f977f94a6a0e4100f6f38e889aef02448e380462370c3c12134ac70c05027a6b7226c4f83b860008f9ebbd17c97ef3f0200049fffece176348071247871772580cf12aa787056fcd7fd1c0e240a414a453be8552281e23350ece24dba79c101491c1a069a45b7f0e18100022ffff5a1cbf786b0806324a8c900b8279313a89a2142fc69a0615aab406119530e243008a09e332e17eaa5c8207486d33d71d7a756b91407ee74de4ffc2498b1a2801878ae61c2c9079cc100cd8de85a45b0cb7a2238051e92e078d13c4658c50200041fffe067b8674c5de4b9d5eb9201e258b85b433cd0842ecb02a59d39f977f74422fa3809a3599e079be401fb0c090cd3cb7c291b25c807ff4eb0d317c45d7410200041fffdc37ac982ed7aa9421b6a581b3bceb6da04c29ca671c08000f8000c8000c7fffa80009800078001380011 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 68720672416) (instOfNatNat (nat_lit 68720672416))) (@OfNat.ofNat Nat (nat_lit 68807077536) (instOfNatNat (nat_lit 68807077536))) (@OfNat.ofNat Nat (nat_lit 604544098262521993347664110799811982181054905870756602190106359972037115847170976490266862611294627106520740699970754749338146242738085136152948317623843015257642210192565125986040446192487508715570493268180250344343752508526715006829682982943858951299173240273288691923618562603214244609396713289444449434391235680947036046978290011591933629563114850860502762676788345272459966449992828804028599615354617878678335723410002116144743183945787585864773010470499434536465590942024559074814109301218487699314892173587231016375918992825502775937981553155659362421553232439634887337473664532149931572697949762834163847181920553742254267337789904062626970071334921135542919381611176937111445799077328605515790299802236333319946894302508149042229759252195588308427746860546557146386623923700043434340590188656247416198263193287265521035180763544095358693158301339680018681343902466129619123509623590966604676712185575674703391660931644051957374920638329327713379892456127175400525146808277038823613890751986482522748367761602124126953715105987427170710929065748206554359513351574516416360926586692912608518880984270955034857034926186449277479343173790583905195032583096268861132111619827743616086923215935070531209258054236908771795930622168599526174360867177532852666587503582894811767743669117636380278604617557038761061710281388748775248770510568855859202624620603486617548596369595663946613093089992887129195728745372096079421344560357930840935327547188804867777547461252002126814797542962599475265220546036046554478267092565727775756702543287426733239825417481367950494364148447273549786999021728813190715925154484866188706508776301710994622806096765743774246395340211720308073155368221948742896104752048516698164887192596747550801082005166618431511612240508811333802591403567508294732270160104086369512589092076172568635444257947585334031101205735777547966369348032927234565502962376353035647075255839574374241312188183005980169686426923517728190611001483002356622395132472292306319012329890078443072352599190182018435711705483160103891107950349428250980933258603903346075061364036593023038723930722627368899001035467213314959294013187395535680312775756907629131239734162080271536383426946056595581635427203140918348967821039262340125629125474237293240558763245802973751615326102727209412511438878095659443735396333081875123822148026727072332058411973255832803460122979276460420816038858681404596401622987432886202065615562235136195090387428696825392607055865396655252314522982894661276680154265434324645974242701856275856754548137497137812299942784674787230529279992395687480627496485335661112104851924776326783859929471963736270790191353178578504192301448198496765926933979870339178199223962748441997783332066167525155689870857944388448231802609564569417284358582599628185246359430476506744504378439461428547047587973496257192063800108680817974719430151390843837120384621788891750822079657139137791246659485713) (instOfNatNat (nat_lit 604544098262521993347664110799811982181054905870756602190106359972037115847170976490266862611294627106520740699970754749338146242738085136152948317623843015257642210192565125986040446192487508715570493268180250344343752508526715006829682982943858951299173240273288691923618562603214244609396713289444449434391235680947036046978290011591933629563114850860502762676788345272459966449992828804028599615354617878678335723410002116144743183945787585864773010470499434536465590942024559074814109301218487699314892173587231016375918992825502775937981553155659362421553232439634887337473664532149931572697949762834163847181920553742254267337789904062626970071334921135542919381611176937111445799077328605515790299802236333319946894302508149042229759252195588308427746860546557146386623923700043434340590188656247416198263193287265521035180763544095358693158301339680018681343902466129619123509623590966604676712185575674703391660931644051957374920638329327713379892456127175400525146808277038823613890751986482522748367761602124126953715105987427170710929065748206554359513351574516416360926586692912608518880984270955034857034926186449277479343173790583905195032583096268861132111619827743616086923215935070531209258054236908771795930622168599526174360867177532852666587503582894811767743669117636380278604617557038761061710281388748775248770510568855859202624620603486617548596369595663946613093089992887129195728745372096079421344560357930840935327547188804867777547461252002126814797542962599475265220546036046554478267092565727775756702543287426733239825417481367950494364148447273549786999021728813190715925154484866188706508776301710994622806096765743774246395340211720308073155368221948742896104752048516698164887192596747550801082005166618431511612240508811333802591403567508294732270160104086369512589092076172568635444257947585334031101205735777547966369348032927234565502962376353035647075255839574374241312188183005980169686426923517728190611001483002356622395132472292306319012329890078443072352599190182018435711705483160103891107950349428250980933258603903346075061364036593023038723930722627368899001035467213314959294013187395535680312775756907629131239734162080271536383426946056595581635427203140918348967821039262340125629125474237293240558763245802973751615326102727209412511438878095659443735396333081875123822148026727072332058411973255832803460122979276460420816038858681404596401622987432886202065615562235136195090387428696825392607055865396655252314522982894661276680154265434324645974242701856275856754548137497137812299942784674787230529279992395687480627496485335661112104851924776326783859929471963736270790191353178578504192301448198496765926933979870339178199223962748441997783332066167525155689870857944388448231802609564569417284358582599628185246359430476506744504378439461428547047587973496257192063800108680817974719430151390843837120384621788891750822079657139137791246659485713)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece854_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece854_q852_oai
