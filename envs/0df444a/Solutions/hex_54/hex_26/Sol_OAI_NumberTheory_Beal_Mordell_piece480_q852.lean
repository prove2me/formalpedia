-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece480_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:06.800168+00:00
-- url     : https://prove2.me/submissions/e94374e7-e381-432a-9d36-f8f4e4d82dc3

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
private theorem piece480_q852_oai : Chunk 19416510976 19422462228 :=
  certify 0x8f00540acf0deecae065bc5700e3a206246035815d7f704b4b653391d35025a8015fd1e8b24a02f92026bbb40bbb26cb7fb040dc2747ad6fb32a240a280c4394663823fb16941002401ecf5ee62fbb33ee9a07f44b7fa7b07d32eb746d52c2d215f77936380d83103f600b7c2b3d0056f19792b2ad34b36ca0698055c1c64c04f8734dfa6cea522974b325128a074dc4c4c5ac09d3702052e691a8db86a96b5658145b52bbde70ee3164100b38c7eae1eec9fac8695a206454e3893b2eaed61b3a268fe591eabdca380b0150fcecd56ba53d00006a344d1b4c7226f3b6a200a32f68365d2ad03c5801ea0b5325d258a0100dcbbba21a3b46f403b7b6c4554f6457d438e01decc580593aabd4180a0c0506062f6b4d768799b22bf00de3dd8d3494efefff54daeb81f3d2b6155d3516dbc196133ad2aa9f39ea3e66805aed44684da8ba0008a0002f8b20a36448cfd90a0a381ce4487fa2ff1adcec01742a840009c84ecdf8e0041cdee5faba817e917ca5300fd9490d9647f596f000af000124180387be777bd89f4b2c0cf29e5cae5025a80d869602c85b0353737f6e2f3b4b01a7b191937e7cfade5c92007eb2e57b90a8939f430319df4802c4f579199238077e435dd0bd63a9c8f1c05fcee25ee2b5a0d9a081a8173ccf4ebf0214fc0df05458e1cb7b199e80c4aa2c5f3917d74ec0cc5f55be40c2924c7f19603dba75c8f7010aeef4033a1e652ebd951ba446481b192834373b022f974503248cff57fd328e9d804a075be35f9c24bb81e9c1590081837549c8f069b7d8ed38593201e4dbb46b2c04046e37ccd783f33515f13ae0161a231bca8b5936f3658b03e98aa787b6063805441bd62a5528545b8a074c0c2263e4b17dcf65c0034b457e9660d0404f5340eb87b94b836c1121a0806c37e7c3dbbc3c5ecbc2b0d6c05b3a02ff9ea1659c7c0e0696f537bbe17ca01d3c0d4903de315825da08cc059a0d41fd65585240017b7173c28f31b5973b582b6035a459cf9c444ad3af80d81a81b61c95dc83415a98047792565db72cdd41d185d1d4520270dd79a03a525f6a11af16d01c300b2db443df637a6af3259b7ad80b5ddbfa2311830f4f03f6ab69d8f6f68d35a78189534c60c58acce001520001b18204b79ec6a39449e38006e4f26ce74a298febc90304875f113cde445578a07056c999976b177c59140237da48aa09695788e281fc6b86ca38749ebf30c0209533646e1b9c35c62818a2f00bf0302314370c041be4cfece8a9fb76060b01915a297ff403f024dc44b8d1de20c5d8069121797c32f8d64a4500ed0355110fb91d72000e1c2543dfa1297eb7240c77bb883136caa84e080a99f2e0d2ff2495efc01639971176edee936101e880855d37c30b09b0e820b7b999942821da6992019a9298b5d8667dbb002ffb45cb6f76abea4696780544d3e88a684bb27cd459f9fd863d4161a481e07c5fb4f6e709e4c100ebecc9a788b9fa32adb42aa0101effba562b4436e0eda6dc1d26e67570f0f0a205ed97357783aaca0014a00010225331dd595d07c6459201abdd38cff11d8057774b00bbc943f5cfe4b9f9a180c9dca0a55677aeaec08005080033800088000280005800038000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19416510976) (instOfNatNat (nat_lit 19416510976))) (@OfNat.ofNat Nat (nat_lit 19422462228) (instOfNatNat (nat_lit 19422462228))) (@OfNat.ofNat Nat (nat_lit 517249040619537503698312059479463866598442310403307176767150605628707472555711320725989092866111548938522224653345814170219312862010107410375043461750419371436656365027825059098901124654667586560952657540371902222957066352624254214786681322544296130031233682738377703383158140986504664528132999624950139058620364337197604895632880418667884884761997485478120191500912210025864693645036307338521298623536387109560610661128566750623939058632694914342029674090683600866246986619058262634346701498776057922060123144353274909443847296637788889955040280854641194750653430217345793032939641845749184218275405713001432165916363070973455909399671427372919833959210142993517366232148216283877355095784605577807173643859540039519902395888136613666066772097146417170665441478751250331333847728303104411868586584992260092969520836881118620345968380657848998369202908644264944189857129106679571271202100739621424661292367098306024423912052067900608916088250662816467713557312463863697318576519049449884183942314977343752676140013233323793382753764395694734109913859721640716085538736684434897120959814982806677668293737979361861755780370666584571986734251963512246958537233534109576194415040717723161543928980611738101168876995861140280418139470731541645077301132559551883601669266250231844683704110961713743755420111608987789909847503330722827629615589978058067724528561371982713736943472742096495703166430334705699821920013422823138088465210653234884986158735599565869959549251999610891596179404657505996696995279060215553048144572041383148725687235996570602859785270042551157168646419252085946706967600090078371650034659671153505711070614712309112273250400626179412651746590724769095756189009900090394961087114499201309288526611113081317890094552782909602087280399045868146074550149731790603068282798230763074553455649271019221369552851118253019631999979419972971180176078456205519456931988039007799200687136029806838605688157105859743915206705562282928897771278538270656721624658247983659626071075806161191644720703033117870943990508117064269501538805373489574268387876682913960839494773336178441540893698878342183172482867295873342560332594524129506832904457616646982203102971767290809992702408630630728235178692928653656009234993774579368753664112067942341585154414771420919841389115267888932753768796016077605267575333395633052284905191982958464788168197785347127411740296275592014645260649689384644927302179379083009687068086768816024351418700988789460350008142992636161428361141239613757793557515368489885851530347987565727674784982074667657049259644655799183113054823152101337575185473130660428753537203428286647134718297525832749689071930754418440932513512251403038243748714865241165077921639470966687500948215450935166206795061286320371065218230044004971888242345480352337870270725076943684518805508) (instOfNatNat (nat_lit 517249040619537503698312059479463866598442310403307176767150605628707472555711320725989092866111548938522224653345814170219312862010107410375043461750419371436656365027825059098901124654667586560952657540371902222957066352624254214786681322544296130031233682738377703383158140986504664528132999624950139058620364337197604895632880418667884884761997485478120191500912210025864693645036307338521298623536387109560610661128566750623939058632694914342029674090683600866246986619058262634346701498776057922060123144353274909443847296637788889955040280854641194750653430217345793032939641845749184218275405713001432165916363070973455909399671427372919833959210142993517366232148216283877355095784605577807173643859540039519902395888136613666066772097146417170665441478751250331333847728303104411868586584992260092969520836881118620345968380657848998369202908644264944189857129106679571271202100739621424661292367098306024423912052067900608916088250662816467713557312463863697318576519049449884183942314977343752676140013233323793382753764395694734109913859721640716085538736684434897120959814982806677668293737979361861755780370666584571986734251963512246958537233534109576194415040717723161543928980611738101168876995861140280418139470731541645077301132559551883601669266250231844683704110961713743755420111608987789909847503330722827629615589978058067724528561371982713736943472742096495703166430334705699821920013422823138088465210653234884986158735599565869959549251999610891596179404657505996696995279060215553048144572041383148725687235996570602859785270042551157168646419252085946706967600090078371650034659671153505711070614712309112273250400626179412651746590724769095756189009900090394961087114499201309288526611113081317890094552782909602087280399045868146074550149731790603068282798230763074553455649271019221369552851118253019631999979419972971180176078456205519456931988039007799200687136029806838605688157105859743915206705562282928897771278538270656721624658247983659626071075806161191644720703033117870943990508117064269501538805373489574268387876682913960839494773336178441540893698878342183172482867295873342560332594524129506832904457616646982203102971767290809992702408630630728235178692928653656009234993774579368753664112067942341585154414771420919841389115267888932753768796016077605267575333395633052284905191982958464788168197785347127411740296275592014645260649689384644927302179379083009687068086768816024351418700988789460350008142992636161428361141239613757793557515368489885851530347987565727674784982074667657049259644655799183113054823152101337575185473130660428753537203428286647134718297525832749689071930754418440932513512251403038243748714865241165077921639470966687500948215450935166206795061286320371065218230044004971888242345480352337870270725076943684518805508)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece480_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece480_q852_oai
