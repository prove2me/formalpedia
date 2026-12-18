-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece408_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:32.368485+00:00
-- url     : https://prove2.me/submissions/de490642-5a2a-4a38-8648-0aff9c3e42a1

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
private theorem piece408_q852_oai : Chunk 15340303624 15343896532 :=
  certify 0xc00103fff1c3ba7c19099244a9695934021e345058935c3907324810fce2770bf2abc6eb672c0794610692f47670069d9606df35b330cea99f3b1f2403f86120af94bcbf98c996068e240fb9eab6cfb4034b03531d694f2693e85510920658b57c06afd64fb835cb015bcdb8ad173e1e8e9d9207b83134bcfd57e023cc702bd4185bc607ba6e1463818d5ed1ac17436b0ee74902d38f97c72e362236ce380f081657a7c91592aa45031f4a50a1e294fe785e381b08e4be996acdce00c501dc93c17b8efe7ae76181fef1f7755a59641df0c0ca9c6bdb5ed7dfc3e080b94358bdbbd758aefc0c1c38bc57bfa4fdc818b7a78c2b393772efc0d2cb5f45bab59d197e06f208775105200cef40dd7672c943768f0ba852681a1d1f8586b0d3da3c1031703bc0e1ff78320820296782ed69039f727040e00f731feab5ee0a48606442a041e2a87edef7140ddb6444aec7836972081bac316e5afdee5b990c0de787b72b3518c7de8132dd372a7c403fbd645002453e8a9385150876181df8fcefcac2ad149f51c054aaf60b77bda33316281806188e714f099cf3d4900c3f0c780d5718fa8fa3819a4ac77a69a37044fc0f5a89cec5176e3e7578e0327c2b29d24d230ff3b240cd038999e8d48002cf8e01646bb66777900ace114092a0f3202d67319a362481a8c3296bdf58ffcedc5021003f6f1f2a0cabbc79204670f43b27a2b8295af2400f00896098db2cb1842481f84e831c9a2d74fac3c90248f48f76f2108e691192064bb4c05856f1d6826b240147df9f1ec0d103e572480d850827ae7d49f4b50c00abef9f12872b343ab2481cc96c6cff0dd349410490002f41a5e17a46d196f9204b523a50557c6e59d01cb033451a29fd6f89edd4a25819858cc653848d8de2a32c083bcba580f1599c20ce480590ca7a011f83d326472c070d250cb17c1b1de14e4807db031a74d030ad49b52c08652d8cbde778bb47c8960153759dcd629bd756cb240f600e09efaa5633ed62818aba62b1c98221cf6772c05ce868ab266a56f793b96008da393bc682378abfc700feed8fe90d8e7a7377920291d2f95332c0f7ea014b037e3c9cbde5b7f471009204a6bf3e777e67a4b79dcb020019dfff8a001a9fff806bc3c812b33132d7119205c673a92e6844f5188f240c6316e0010475ce27fe481eda33cf4d829dfc6d450259690c3dd3826d43e8a0373627ba2781dd28d694b0112958f213472a56b8206a4b59f5464961b07b1408006d800377ffef7ffea80003800018000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15340303624) (instOfNatNat (nat_lit 15340303624))) (@OfNat.ofNat Nat (nat_lit 15343896532) (instOfNatNat (nat_lit 15343896532))) (@OfNat.ofNat Nat (nat_lit 1623747572381282603103221865161138150334429439587992401530288567897123437995528125274305465765449823977485825005123864134285451378938986621091489354103612534135010742835137314437082926587526070603570425875469781681020040325922135893755492099969158952806371560049936859869596048687995508147812601142065585154056729764202852060455897611940118441437818919642903540475420441739788800400895323382573884941564711616404859168456230542381882532024738466969368653137698939963341854399966157776692920846683829580050404258607257590334717313761148018187458110630964222735867047418849872330187873221757627212934492183365197921120914355972025130044799507318668988874733576783978283693056514644668823901009784671483636740632321627318127821363882504322683421408971984489511287964906844599996709068516431881310686580544576008987248200580361588529103517990859048091251374548358530781281804708555020440563648295908913203450308179354116930093144870033877312964511433055733177818923638336601571815666384370443328503990496808354108894625904473084963115076985794110651601156056467435759316881376726443262604155616489848591170865370413098500727188579758179918176478456703797792383063647230289586390270757590952422885476635509454331859224874305565697452244671437132005419193801829517549242799457860311314109516945626310885628479569283371614725757298925063560142263280207382802385846063022344332888087876023087768892055962252860594143471391825271152169507389916487641039729820060889084059614362822845248463243027617444592821040115612245837889035723607893194131073435116915165279452452351913166505498549776488727912358665342776240707192074234420535157142839660083069951785827617761531925155858403495585592110186391919788831240872646420276710894123174147193719900485153416070984588616451211258836859759595999169962873941317711070169320150761495083021044927693658715355628546237254011878372376238518922213666023055413668520243595370174900135239091098975298754526371473142578389820973808753110816212961856987276953977343564676295827275530152701145598434429239149993369401237878240968167256806913918358585500279586448709905214527786288904306146994752572553312531588917946801456101086314426093492785354260966508597300846258210079244291) (instOfNatNat (nat_lit 1623747572381282603103221865161138150334429439587992401530288567897123437995528125274305465765449823977485825005123864134285451378938986621091489354103612534135010742835137314437082926587526070603570425875469781681020040325922135893755492099969158952806371560049936859869596048687995508147812601142065585154056729764202852060455897611940118441437818919642903540475420441739788800400895323382573884941564711616404859168456230542381882532024738466969368653137698939963341854399966157776692920846683829580050404258607257590334717313761148018187458110630964222735867047418849872330187873221757627212934492183365197921120914355972025130044799507318668988874733576783978283693056514644668823901009784671483636740632321627318127821363882504322683421408971984489511287964906844599996709068516431881310686580544576008987248200580361588529103517990859048091251374548358530781281804708555020440563648295908913203450308179354116930093144870033877312964511433055733177818923638336601571815666384370443328503990496808354108894625904473084963115076985794110651601156056467435759316881376726443262604155616489848591170865370413098500727188579758179918176478456703797792383063647230289586390270757590952422885476635509454331859224874305565697452244671437132005419193801829517549242799457860311314109516945626310885628479569283371614725757298925063560142263280207382802385846063022344332888087876023087768892055962252860594143471391825271152169507389916487641039729820060889084059614362822845248463243027617444592821040115612245837889035723607893194131073435116915165279452452351913166505498549776488727912358665342776240707192074234420535157142839660083069951785827617761531925155858403495585592110186391919788831240872646420276710894123174147193719900485153416070984588616451211258836859759595999169962873941317711070169320150761495083021044927693658715355628546237254011878372376238518922213666023055413668520243595370174900135239091098975298754526371473142578389820973808753110816212961856987276953977343564676295827275530152701145598434429239149993369401237878240968167256806913918358585500279586448709905214527786288904306146994752572553312531588917946801456101086314426093492785354260966508597300846258210079244291)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece408_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece408_q852_oai
