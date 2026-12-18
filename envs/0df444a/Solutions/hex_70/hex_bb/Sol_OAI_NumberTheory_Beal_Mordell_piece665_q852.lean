-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece665_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:30.719002+00:00
-- url     : https://prove2.me/submissions/dc31e15a-6657-49e6-9179-159987f20a33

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
private theorem piece665_q852_oai : Chunk 37877645160 37898683696 :=
  certify 0x1c592e38e12846e7c358e01ca5e80f8a5a5c5d94bcb006fe1f4115ab732f10f920746b3f0a5b8f850d85c7008ac77671772e6faf1d92074b54a321b5ff8d40ec22a12438666568d78e00cdbebc7484246a118c703d56eae83c3063db228a064c38fa879c565c48447000f5da4129b05631c78a013d0dde8ed4a74dc3c3038bd60b3da571a89ae8a01f07cb1efa79351dbf00016ce88d242fc60261801a4b2ca178d8d174c10200092000180e9cfeefd5092f1a5792016f039a072674fbfc60cb00d9535d75911bdef6b8a01b7b4077b1f64fe60314080028800055ea9e99f793d7beba88e00650a790565bb68584ccb006ed5bef753633604ed920199717dbbba66cc84fc70308bf0026c47a67d40e380aba7d9df9942f9aafc0f19067cecb521488c86069985358a54bd5174c3038cff09c63c88afcb8201e46f5c8a96993fc3f3734028f02c92a67d3c0be08069fa31d7c9df4247317cd0325dca89e4959ea2f82040014c0002c1f961563ef5fd4de4f2401fa8733c5a515eafcc648077d7c665e4c9bbf2a3c9005e8df2ce46f5aeb7aa38075b0aac19243981bec5000facb1fee1edd02b82065302458ef5ff8d93464b00a8a5e69115a8b477a01742d19765031f40badcb0165ccc3f208bea9bdf81cec57ef67c5beac0fc055cb84a72c965ef62ae481f9cf6a51715be861cbc9012f1df53e5678929d81000530000863ba1a31f7fac7f930c0b6644910bca4591dc864818eaf46688cd96dfe9b1c006158fa47ccf6299986038cd7a0421718d2616acb032ca3497faae3ccad819200e769ee913e8af1af402f3bdafef6878449cd8e060572014d5ded3a28472403a45b4c6752186dc4a28036c7f2fad123844ec0c7e11c2b582e5e2099648100055000085ab88a999d5f59b900f248037f14ed2bf926a581f41efcc3727469e0c4500dc176f4da4610de3a180537fd89f4de67220a054d00ed8e5e8a718da44e8204001540001f6fa36d3ba44e791d834b03a68ca823125580dd116580c7dec04f71852f3f9c500fbdd91137140c06dd5e581ad0aff04712325fadec900d8ad54bda8171ca41792000e90063d6c92450e3140dd4ea79f6adce82cd6281ff3498b53c64c97bd00ea7699989c3a91a7820634835fdc20ba6da3c3001ad716191e66151291658073f0f8b1f9eeed40e1f2c07583f207f9e9544de81cdd409c6494e494ca7d2c0e6a844c70825a19908e48019848525580237dbd0341f18a810705e77f559207053810e6e38128e40e6c5437a7cd539a5e8075d8a1dce035521bd00bf3a64f1448b6d1e423804b8e827a5201c8defc5009fbc50569b7e1db8192630786b9ee0cb9036130fce7c8b8c24c1d19a0196c2ff2d8f2907ebf009e5ae975c0bceb044e79a041471d75d7e70f523f00e9b0d3fdcc92efbecfccdaa00b58c0579e0484d3b800298000232207cc725dfc3234ef9602f50c8072e22e4f82dd24080029800208000c8000380003800018000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 37877645160) (instOfNatNat (nat_lit 37877645160))) (@OfNat.ofNat Nat (nat_lit 37898683696) (instOfNatNat (nat_lit 37898683696))) (@OfNat.ofNat Nat (nat_lit 4759165547055946742922490662996965417128679949420552157479466090281517265704803694728407669904299487754701288972018398767675980249577807077836570494131107468232344927758821745946223943667324723985034722010485781490285898122429233731800176566609191505299544838851846934652161393175898253414443467535832575520324783101671437691261499910295757853683153698646402325353960481463421425438441737749937826232202620727950222937260974876966068137742776173606068080979921200767851853223082567529372780935622293063354824606017681944516036436456193639481604755109454986552167240282539087428433684005713528133779244853793509510158177788099699450723124124082622667520168932650862165124722875389906514009290410908592622826227786028856583120991861704657439986297385484351020256943818283199825223302982935733370339713322244096578683936618995391656266788184458875364010865033333216492414606353924369525134477273030568176750205158166590110908172338201897352931145570533650884469859209188694510148559227410029768788660476232456147740683574271595365232153443161311935988289775127610297518444021540811530649294930479186194138986899949368386894933606072919895660519902307387738523789918310249046307711285845514827395504493366995789652387246597365584997419448421671858358730692215090776500651166165772712459563063122332080141845551057243412430347860759530400735874578405395116724538922878176203231260600483843430448223494121694232115301656732994938067350932935866165310420535385603500519880370030554847095024854299315661583926638078442428474457903729559159694765536175025808569752345101496988521791126895192044770920791502627397434361982175088854027073519602569542759582582435906939693984331268935310136607749718237116180696824562350084036442781142862419002177692088040462738295259713397478721511972048364307569926113854176078097824124527853341751922949933298006401991108041604088153054415095630028216511009895776464529401819587799935404385696792629624561023888410695903996825917556732158411560600396719857998433359622380767833103215517461230149483713566901214576590234296830128807590242870619731835935163856416750437455467128465888852093101522924045049376074688082679759877013910366660078814883620789657615598988447549574355613754971890274130002733832082164708178820856356311804173264511284787362132852512879916649484881424116369436772768826312229673498292439769078268147682281404164189271421631000579939662776789698046478070555052873210889549011836353014497577782534332375457307534558306565043358156073157443518515629481265539812666245467056739523391368543968516383240387904922180492752361848433469292553) (instOfNatNat (nat_lit 4759165547055946742922490662996965417128679949420552157479466090281517265704803694728407669904299487754701288972018398767675980249577807077836570494131107468232344927758821745946223943667324723985034722010485781490285898122429233731800176566609191505299544838851846934652161393175898253414443467535832575520324783101671437691261499910295757853683153698646402325353960481463421425438441737749937826232202620727950222937260974876966068137742776173606068080979921200767851853223082567529372780935622293063354824606017681944516036436456193639481604755109454986552167240282539087428433684005713528133779244853793509510158177788099699450723124124082622667520168932650862165124722875389906514009290410908592622826227786028856583120991861704657439986297385484351020256943818283199825223302982935733370339713322244096578683936618995391656266788184458875364010865033333216492414606353924369525134477273030568176750205158166590110908172338201897352931145570533650884469859209188694510148559227410029768788660476232456147740683574271595365232153443161311935988289775127610297518444021540811530649294930479186194138986899949368386894933606072919895660519902307387738523789918310249046307711285845514827395504493366995789652387246597365584997419448421671858358730692215090776500651166165772712459563063122332080141845551057243412430347860759530400735874578405395116724538922878176203231260600483843430448223494121694232115301656732994938067350932935866165310420535385603500519880370030554847095024854299315661583926638078442428474457903729559159694765536175025808569752345101496988521791126895192044770920791502627397434361982175088854027073519602569542759582582435906939693984331268935310136607749718237116180696824562350084036442781142862419002177692088040462738295259713397478721511972048364307569926113854176078097824124527853341751922949933298006401991108041604088153054415095630028216511009895776464529401819587799935404385696792629624561023888410695903996825917556732158411560600396719857998433359622380767833103215517461230149483713566901214576590234296830128807590242870619731835935163856416750437455467128465888852093101522924045049376074688082679759877013910366660078814883620789657615598988447549574355613754971890274130002733832082164708178820856356311804173264511284787362132852512879916649484881424116369436772768826312229673498292439769078268147682281404164189271421631000579939662776789698046478070555052873210889549011836353014497577782534332375457307534558306565043358156073157443518515629481265539812666245467056739523391368543968516383240387904922180492752361848433469292553)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece665_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece665_q852_oai
