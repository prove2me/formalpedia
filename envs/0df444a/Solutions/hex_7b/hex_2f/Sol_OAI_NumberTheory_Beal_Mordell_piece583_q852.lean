-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece583_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:44.636749+00:00
-- url     : https://prove2.me/submissions/5e67c54b-569f-40b5-88d0-279e2a9fcde9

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
private theorem piece583_q852_oai : Chunk 30057183492 30069218404 :=
  certify 0xb99c34f5ba9d958f65140dfbc6fb56f3a515b7e01a28c7d02af341dfc4300ab880863664e85c2fb9201e64c80bd2905211f040c354e71ba12afb9da080fd013c371664d793d0315564c938df88fd2618070e5faec67326a0bd01d93a8d3bc1dfad1d803899e4a96b59d1b3023a6550142f239e39dd991b7c0ece3b49775f5bfeef1c090cbcf1df9bf5bdc807f3822501a768945d8833c000381f6ca467165ca54ac99636543e7114d240e282cf676e53ec727e015e9ce41f2a07fabfefb4f012e23a6ea89f429b7602016282fd8842fbde14d00d61f397ace51940010bffffc0018bffffb982bccee34eb123b884b02cf949d2bfdd6483f469207e3c5c6c12597fff6f14072ab72dce766039ec8604570940883081845d674b01c84b9ffb23f9e3f1820436d4b460d4f5d0bcfc7008f16cb4ed535d513123808fbdcc6a6ecdd7c70c501bc7c9eae574d7fc5f81cedf8e97f5c76a134100341e601198b1a0fd21819d2b0e4a04e6ba0afc069f96056692a2f676066badb2fa807b1df44301b9c9a6829cef4dc8b3d9a06798e9f2730eedbbb037c7ce46ab813016c4449a01306ce39ace378a31072408cf18bdd8d8b86057e0752c8b7345ee376164d24022995f3cd98589a7601c7f9d913e870fb189b24030b81efe1473af75e80d1c42c04f8948116284903e36439b1d1f7f0afae3805768313c79e6b96ec03da6dc7db17fe7c44a281ce1bcf1ae717c75870c016ca9375dab83715c8600a0793a1488c3a86e88d225703aff78be44765c69faefb9187a98958c056b3340b43d869dd3148912e0818c025f9a39a25d4ec077b6db35c6201c467e01d9274b60fdd488a4e73545640be3670e2118b987a9ca773607d3ec0885c5027919af9d89cfef17a00377ceb90e78c6794d22db540d81d5b1d04695dce81f396599bb999731140c31a89f1cf6218800c7158446623b9c1ecc4d030c6a27c73d8861b12df502010b870ab4b1400afd98434eefe3ff64aecea804a198968e674202ebe33110900cc7f5fa13ca4819e423995fce59453d00e03f2b6d91a598b7c5686aa0460e0b3486ab932e81d3082caa5f8a7a8d84a7818054288c594ab3800317ffff800317ffff9c1ff3c05c5c63abeb8e0677c5d68b380b77233140c4739cfd6d13a1024a2817a4aecf3cd4d170fd0c0d285dff5b68c2dd7e08073500e517c1a6eb4c1003ad20412b29a45de5f2580d2b5211fde6cd163d029e9583e86bb7300ace38182a5692b184ca04ad272c0d3b6051379b9a0d2dc2481aee3e928b56e7a0ec0d6d56fb14bfec77e7e00e401fff940283d9bf03d58050d77640badf37658044e1e79924960f69c100eb8e9fea92c748767163a20187074c6afea3ade8e178c8c3e51c306a4818a35e057423c223b4103e418276f90ed9fd388a06961197d714cc3303097482963301e9fa4d6580a2518afdd4f924b9009076e08f137a9ce41a416981d92ebd62bd899b4f4611f42288c5340bfdf79a0677f11c427eeb32800317ffff8003180017800027fffb800017ffff8000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30057183492) (instOfNatNat (nat_lit 30057183492))) (@OfNat.ofNat Nat (nat_lit 30069218404) (instOfNatNat (nat_lit 30069218404))) (@OfNat.ofNat Nat (nat_lit 55055867174314514415731193280176826049223687526351873077454412124074443351154482198420053150289148563640054253752237110874757953278798768907676454126942870477069234508078294145010642051703093369149982327570113971865769704685429590684190027334363131264574601886789050836474534643156830874247112660128684300661168321444658445713014885006846120835042148537117096819774889259059215210695853988421072767943793888242143881530404832099873261881566990658705802236496173234781646133879621632744320516397664775135777113336609788890461871991774677143030926080363206594831440424619712392657847116617313883888912702012658714189298567219941407834764739976743141330952276895276510250890381875447234018840936613636822955334855483172244732853347403571688186188604272198226803701044260210665088694279734128720611047123040526296380726744938916659106833448976727440186507572705262676562268001954741869822289659050848498364276978135960503544056806468476905183452694091702943356984966027207030080454781580026833322952239225450235680363039325513481120217244905434762092936374301236831827734615726830590412319569371716649449823218995853108278898486055560169708470405341808577499029749542887958854299155360541085652240089889915276064402010954325787989011504890824647346138545476251212670288316913168947842178186151394932158360053112148303738847729204550620257882546592894001418838177776595474182324358303118100633355438163513840840200439377207027391053007511333431896155779638144344979107471365796712931432737234547300065103676074260810212522520991140456840221149639140294257100393750924487664775580274053526719443442881184603901793040617325760956295671511543090745336725950951573895960787139278190930544096909721222442651686090065131678062533582924285685312644034077211281335180412402258779076671319513078538597202092332049793107913484862640911759202588000512637481756427902270154966579468182638030843720920096546955557240161491224635465481730079275773678522767166679585021766507221847522401128220077959212774111886036089320012347332809680532220042216471922878653368712319767773930947304054874263227949926476238476485160921641102830179386919286917031207967611387861990589344366231514109144502971240185443023036853338729483222666345587035671925528113578433829117611824994639319416370268055684693373344793308903174399151014765264211687170200755604595988458275929314610086896173865619700702315413328874309039967325916931498670107077304532294667968694347433731310029144653754655200816544583006168403306713276818836777821209510372989770372065689175264391106839480718588326448897348921252032765436321977548050804191451576400296780517944858015751857110996569034111972286007064311365639) (instOfNatNat (nat_lit 55055867174314514415731193280176826049223687526351873077454412124074443351154482198420053150289148563640054253752237110874757953278798768907676454126942870477069234508078294145010642051703093369149982327570113971865769704685429590684190027334363131264574601886789050836474534643156830874247112660128684300661168321444658445713014885006846120835042148537117096819774889259059215210695853988421072767943793888242143881530404832099873261881566990658705802236496173234781646133879621632744320516397664775135777113336609788890461871991774677143030926080363206594831440424619712392657847116617313883888912702012658714189298567219941407834764739976743141330952276895276510250890381875447234018840936613636822955334855483172244732853347403571688186188604272198226803701044260210665088694279734128720611047123040526296380726744938916659106833448976727440186507572705262676562268001954741869822289659050848498364276978135960503544056806468476905183452694091702943356984966027207030080454781580026833322952239225450235680363039325513481120217244905434762092936374301236831827734615726830590412319569371716649449823218995853108278898486055560169708470405341808577499029749542887958854299155360541085652240089889915276064402010954325787989011504890824647346138545476251212670288316913168947842178186151394932158360053112148303738847729204550620257882546592894001418838177776595474182324358303118100633355438163513840840200439377207027391053007511333431896155779638144344979107471365796712931432737234547300065103676074260810212522520991140456840221149639140294257100393750924487664775580274053526719443442881184603901793040617325760956295671511543090745336725950951573895960787139278190930544096909721222442651686090065131678062533582924285685312644034077211281335180412402258779076671319513078538597202092332049793107913484862640911759202588000512637481756427902270154966579468182638030843720920096546955557240161491224635465481730079275773678522767166679585021766507221847522401128220077959212774111886036089320012347332809680532220042216471922878653368712319767773930947304054874263227949926476238476485160921641102830179386919286917031207967611387861990589344366231514109144502971240185443023036853338729483222666345587035671925528113578433829117611824994639319416370268055684693373344793308903174399151014765264211687170200755604595988458275929314610086896173865619700702315413328874309039967325916931498670107077304532294667968694347433731310029144653754655200816544583006168403306713276818836777821209510372989770372065689175264391106839480718588326448897348921252032765436321977548050804191451576400296780517944858015751857110996569034111972286007064311365639)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece583_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece583_q852_oai
