-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece522_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:18.142117+00:00
-- url     : https://prove2.me/submissions/50341fca-e3b7-4355-a96f-1062fc61a51d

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
private theorem piece522_q852_oai : Chunk 23124014860 23133124584 :=
  certify 0xeccd8fda58644a9d1040e9d7dfd386c374f80e281acfd83bca6d74534611c027bfbf84934049962b8e019e4985f96272f2697c700d3c77aea9a02cf87ee381f1619a87228e2ba2c51c08d0ad804ed97d3f7232481a6f82351719eefd1711c0e8ed6aea1a7da3da99f9606f5ccaffc186fca3e6c70325532fee79660b745159a01577ac38a05ec4344a27340800197ffeaf88f4613041be9e4d5e9607b76daf332310d3ab444b0399ed8e72746af86676920630f7e2f4840394246470290971fbb1439379a8201e7a6abafdb36cf0ad4700bc5487c888c19eee18a05d083fb08d642c447247024ebd9bb2c6642b5948a060f30d7ecaf5af8e84c703dff3d92ed4fbb232820533923c8fbf9186f1040c0217ffba8ccb2e8de281f8d7710853780274945024f58e5a8d10685f9c8a07bf8d6059955157bed1406d4995d61a85f032308e073420c3b19c986b43a4703288ce5a04330ff4faa381ccf2bc0db8b939d29ac902e52e3ff826c3dbfd263806f693390d73805a4745036dda91a693cca41c89e58033572a3bb29b278a751c0c3edc2dcac377722aba960621caafb3ee25ab4a5a4b02bbdd67d6b8ca0f6e54a5807d882e2f74eba319411c0e927117af3239405ba28120d89d45be344f754349034a886b3af04355ff132580db5a493ace511cd84372c08003b7fff9d17d3f9d525b3927856268152fef193438ca870b0c018fd74a7c8d9e813c2a481fb788e13779c35e69b1c0d369003221c43ef76079bae86bfff585a8f5140792f47e1f9bf8c4b7e06e8b796b646fab4abc3036604a83723fd2ad6c8920650dd409126f22f31c303ece2907953973f1f436581fdee72a6d1afb07a9f32c0885a3c684fe8f09db2e4810007b000047a284bfd345316d515b4d03820e5168efaecc8f179205c350ffc2eca3af5eab240bcde104afd47ba311e281a611dc076da47b9cfc0d1e4f5f82d68e06a8a28137d83c82e7f66e58d0c0ce1a8444feb7319912281112e68fce9fc5a0c2c500b5b4dd73481d3a988a3806212bc76a24a7b4afd1c01d41af4e3add82bb9f8e071aca3983d5ab6832c303f72c827b92e3cf9168a053ed9860ef3a45ed1cf4b03b02aafa7925ee7feec258135cd7aae38056eee8a4903224fda725605257bc0a5810007f000137815211ee8a45d5c6bc900d15476f8aba57ae3ae9206e48fe136a54c79cc80cb0257a54268f745528a919206faeacd54fb0b911fc30072d9ff75bdae5aac08a07505d4a43eb6068f623240e65a565a9471c833e081abed9781180a45972672c0c175c43930ebf4333e796040021400086e2e2b992275d85219e4b035a478c4d17dbd27bf7a5815dcd80ba7c809e75e412c0f6bfb618ad89d92571a480f3d2a15cb92f60706b4900b13d5ca604675c63e6381b8b810e6fedcb2f2f91c0c7ecbc0b28136732e081a2962093e6308e7334c9003ab412a8dbb51687a03d395dd0c6a900294ec703ded5f072d2d8a0a46a381922e89a377efdf719849036b959a72fb054965f810b7ec03c8c2302de1c92c008db22c962bf62078860653f0974f51feebf4f7d34080045800197fff17ffea80005800038000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23124014860) (instOfNatNat (nat_lit 23124014860))) (@OfNat.ofNat Nat (nat_lit 23133124584) (instOfNatNat (nat_lit 23133124584))) (@OfNat.ofNat Nat (nat_lit 36629216516823404901126062270090980447556991843772003371781670259276532090587618764563173296358172494883362599994453205967614091598500144185966525830548272893737733455033762556749740482779358805357738894495343066798323739078168562607358001035958425909569126049201781446675641548467006663953238700369176523442389298711545815752248704556793611580198360001360519843917158936952428938062557229283644482679203489099665956494407795126309439849924729938580183547068533279579309434114028839675561981027902883181813315317785127398540928081045862308920390914751514715967578576487774916234151304263223603616740688597522876232323190490124252884811145626948164059177614963668929127874261914602589702739968291703655656530813671672250635638911502950466689155929451344744276162296616734960068133012327762427858071147226299018191968408722227665558156758282966919318237578962216348916176035648754619763791237941778055722281646733945859478521971882366125402483811628241844008117324918170452122856654867269535430880794932837299368306364822592759379568798931822099199654143643741539366714065160280073399477736906936856519345883029987264063498143507522880375046541447595737216290757013994410616895632564118355275090727982726376465551000354615659130692491138604319305154649826828201655812935222551752346942948705079421761187903594385120581629137270871271539705342036856462890486469524116739767197307949489558153853753911990985035641838694086074128970147515656063997632257066988514063920599629474225755930748186158470713300009008700548233696785865215045419692317660249713232802511347224208970142909720339789230547518705063784148937963049425673354018047448316136135117384807174825438730238061092667215792686023917497286487605471908475448560015297540345029286300375525686691365237293138264668058237587158329131524771832379315833789776779939504018513140076612156872156867983337693513991359987567988511246452428870519998541823870128367722735610169007978604378313757141042273275738014785852570806956290101886542988385954011318215268044241577787111503384708995254379683244427043645727578043380763032126847062305205680363248474098917209864797093174503818975361088910749322830376649244804660071019856658160376119451292938473712415577479530036430050115952529331116320142413482375984506690701373365026705644959428232423183447849218353012047771255705073905044577649912136548828696601932738118651785132773595197738494705272688575819173385937683866410135643423660823966846015161098922674345376728378394003001586388668441868496598193085598135413734634567389022339669084347624447668874053569893287229367609713267074928095495828842801594280427537357068149492615923664143212191704359006717536382320940529651900844985575392975368815746715855252611584249750284744914141443371385872119758853) (instOfNatNat (nat_lit 36629216516823404901126062270090980447556991843772003371781670259276532090587618764563173296358172494883362599994453205967614091598500144185966525830548272893737733455033762556749740482779358805357738894495343066798323739078168562607358001035958425909569126049201781446675641548467006663953238700369176523442389298711545815752248704556793611580198360001360519843917158936952428938062557229283644482679203489099665956494407795126309439849924729938580183547068533279579309434114028839675561981027902883181813315317785127398540928081045862308920390914751514715967578576487774916234151304263223603616740688597522876232323190490124252884811145626948164059177614963668929127874261914602589702739968291703655656530813671672250635638911502950466689155929451344744276162296616734960068133012327762427858071147226299018191968408722227665558156758282966919318237578962216348916176035648754619763791237941778055722281646733945859478521971882366125402483811628241844008117324918170452122856654867269535430880794932837299368306364822592759379568798931822099199654143643741539366714065160280073399477736906936856519345883029987264063498143507522880375046541447595737216290757013994410616895632564118355275090727982726376465551000354615659130692491138604319305154649826828201655812935222551752346942948705079421761187903594385120581629137270871271539705342036856462890486469524116739767197307949489558153853753911990985035641838694086074128970147515656063997632257066988514063920599629474225755930748186158470713300009008700548233696785865215045419692317660249713232802511347224208970142909720339789230547518705063784148937963049425673354018047448316136135117384807174825438730238061092667215792686023917497286487605471908475448560015297540345029286300375525686691365237293138264668058237587158329131524771832379315833789776779939504018513140076612156872156867983337693513991359987567988511246452428870519998541823870128367722735610169007978604378313757141042273275738014785852570806956290101886542988385954011318215268044241577787111503384708995254379683244427043645727578043380763032126847062305205680363248474098917209864797093174503818975361088910749322830376649244804660071019856658160376119451292938473712415577479530036430050115952529331116320142413482375984506690701373365026705644959428232423183447849218353012047771255705073905044577649912136548828696601932738118651785132773595197738494705272688575819173385937683866410135643423660823966846015161098922674345376728378394003001586388668441868496598193085598135413734634567389022339669084347624447668874053569893287229367609713267074928095495828842801594280427537357068149492615923664143212191704359006717536382320940529651900844985575392975368815746715855252611584249750284744914141443371385872119758853)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece522_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece522_q852_oai
