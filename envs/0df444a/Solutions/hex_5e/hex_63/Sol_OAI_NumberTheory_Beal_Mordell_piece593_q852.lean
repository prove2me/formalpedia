-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece593_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:56.462563+00:00
-- url     : https://prove2.me/submissions/3b2acd5e-d821-4fea-a85c-b611eb7a4645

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
private theorem piece593_q852_oai : Chunk 30353650936 30368024856 :=
  certify 0x11a5ec4998241c7c7bd8e00c30143357fd82b52514003a0dcf727cdf9b96081fa5bff02882b8c84c100cbffef029c9231976180357f63af69f9ddc6c103d9eb705ca5a426eb8206b6ecd9b4dcb6298f0405959f53ad953c7f9cdf6680e465f78b3353fc08ef1c06711d6069117c5d77e03ab55a7e2b55f6ff74b4b03989b3ce3a3e7da5cd79206d96455fd416cb6e19b24036e015d086ac9197601fac518314ac6211023240edb29e93192449b976280a78ca14c3beffe4ec03613eb3ad2baa2664c8e063ca99993756f63700457a06a50332a717d8a011ca1d8926217537003a5988f0590fcd4775658063aedaa6bcf967e670c03b660a9428b631276899600aab1733afa42cd7bf003ed5fbfa1f213a633b27a20361f0bfda78a8cd3b3d103f6588e920f77479607302ce5b9b4e392dbf006a820a4e38e306b1f81c5270a60775d076bd0132db3a4d0d0c1ed76289a01b0e8ea8c45a56c9431407ae976da52eb4da8067803ffa8dac69e18e6cf4c004ac1984e7ff186c655fcac31fa8b66570c0129dbf5aa723d0d109e54b6c8072721f99658a664ebc1990f686fb7cc0620c8e005f6b5ad0f3184b7bf0061fd49658b36f4e55f48faa0140ef96951075236e81825a1526818469bdce5801226cc55d802cc60008e00002000c1ffffeb5e03506a86a4d0e52e581915b9a3013bf83d860b2c0afb312df9df25ec3c28e024e006f25d2b88af5f47002e192fcaa755b804f8a01479b508e1c0db4e343013939bece3d174da9f825801e39bf0f25fdb548fc0c9b21fa9ce80e624ff196006a883b30e112dfb8ec702673bd2e76f1aba2a82381da16daf8e2ee3d8ec01c24081929e8ffb3c6281c164eec464dfa105c1011d48cbcf7a0707391b65819e5b661b53fbae33410062ec9a6c78cef9a6ca0c7aa071f4f60a2c978b36f3795dd391942a357c699207f3c9baca2f2ac40c0ff311ee0cf5173686014eaa99b439703b2f40dbca0169b654139477e6681aa31da22fa3fc1f2fc0cf9e55a9b1be691c8065c0f3cebc35ff5d70cbb4c0e017415827055db400183ffff40017bffff0c1146c24777d375c964b030fdc20b7c4a49c040d6580f952d8ee5adf32d05ec900b72781b9e0d01ce8b3920142255e5c97600ebdac700116314daedc3d7d4820398d0adb576f44a51c3022c99e5e3644cad628201787d934c3e532422df24052d4c17d8291fcdd7e00fb10fc5e08ec43f22c703658feeaa9f929167a0067ef14ae38b4955a430091727f4262949d5d486fabb20776690f76b835bb6fa000b9ffff6000b9ffff3b20dab15c6bcc0fc539207f13754378531003317cb02278d65e4dd8a2a6108a043ff24523a2408f0fa72408002e80024800027fffa80003800018000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30353650936) (instOfNatNat (nat_lit 30353650936))) (@OfNat.ofNat Nat (nat_lit 30368024856) (instOfNatNat (nat_lit 30368024856))) (@OfNat.ofNat Nat (nat_lit 2659894621987670303753199970024075621797976058858489302460503206122643339250339079175116237295355237559721573771624791811408361999284542572796290386000054716065092719340765642006577632868576159797759932916282916109057783072154980170209270419008823604763462792504171538277364409083746930195694870355494842061864047304497929427454148103295684686177553681663050732124122145301061182257341111855694960582808712477956319426209939645633574607441168097895493444242798884666143334491596074740970658825793893886806657032876155349947900894172691263671357817883200626508673880979386249948149012745925334691763668859659020790462058718455129696917522379341393815996738488550896392986589791610174648646902236788992282033469611307881515537620783626742547125597175263799404068477537969251222428949770873083114762103380225180867476585249105087000414698065760543294455207445799344220065868610303754029839239496134929928222677054475677462945563601703376005748455905108523084275582449405445973751117594768361708810082871843222962606398448638744349522706609045206923548889330824803881660107127330409517552982099916232942994013497945838969861998800108311409894484027911638773256751045234360511817039906592373179767582805771915922432878713645873124969892867352325092610275597113446856846560902826605995953186817932859001233604485472875938696123899925284830085526342742044114497149690541492176859413473806476558879561113698054195926840839740983647730530572276858899821483409902663246701550213293704757445372502973976192053619096036272921746604823672475390513618781634407641510195594306164841535209712694882149362327815950473212501739503722096464987548220653548927309272640915200245963634960808960973521480620513459173170583138265487558919771839845329120488185519402474045943999003870729822534958482905398031259845777589852486309293063536843070124405389102618282156099262411006132463257470456109499859378179503936871500319944853896057035965423500213993632610711232722556697950881074613766821764730409710912533753206688741994316743072917780548519755088675070797426917957817500900788655715596925538988029286272654085955404926698127401381187382742790961798976293509137696764628981730736914950717933912416957235769952825821462312707821977975005644186673115337684478984314449031934866144779411557665184670072185528918818875414255688299304796071036077810816893031993697539281561644597259796137833525273474260544893813784583) (instOfNatNat (nat_lit 2659894621987670303753199970024075621797976058858489302460503206122643339250339079175116237295355237559721573771624791811408361999284542572796290386000054716065092719340765642006577632868576159797759932916282916109057783072154980170209270419008823604763462792504171538277364409083746930195694870355494842061864047304497929427454148103295684686177553681663050732124122145301061182257341111855694960582808712477956319426209939645633574607441168097895493444242798884666143334491596074740970658825793893886806657032876155349947900894172691263671357817883200626508673880979386249948149012745925334691763668859659020790462058718455129696917522379341393815996738488550896392986589791610174648646902236788992282033469611307881515537620783626742547125597175263799404068477537969251222428949770873083114762103380225180867476585249105087000414698065760543294455207445799344220065868610303754029839239496134929928222677054475677462945563601703376005748455905108523084275582449405445973751117594768361708810082871843222962606398448638744349522706609045206923548889330824803881660107127330409517552982099916232942994013497945838969861998800108311409894484027911638773256751045234360511817039906592373179767582805771915922432878713645873124969892867352325092610275597113446856846560902826605995953186817932859001233604485472875938696123899925284830085526342742044114497149690541492176859413473806476558879561113698054195926840839740983647730530572276858899821483409902663246701550213293704757445372502973976192053619096036272921746604823672475390513618781634407641510195594306164841535209712694882149362327815950473212501739503722096464987548220653548927309272640915200245963634960808960973521480620513459173170583138265487558919771839845329120488185519402474045943999003870729822534958482905398031259845777589852486309293063536843070124405389102618282156099262411006132463257470456109499859378179503936871500319944853896057035965423500213993632610711232722556697950881074613766821764730409710912533753206688741994316743072917780548519755088675070797426917957817500900788655715596925538988029286272654085955404926698127401381187382742790961798976293509137696764628981730736914950717933912416957235769952825821462312707821977975005644186673115337684478984314449031934866144779411557665184670072185528918818875414255688299304796071036077810816893031993697539281561644597259796137833525273474260544893813784583)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece593_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece593_q852_oai
