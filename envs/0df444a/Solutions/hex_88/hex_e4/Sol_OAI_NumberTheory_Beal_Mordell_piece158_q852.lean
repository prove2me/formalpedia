-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece158_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:54.288679+00:00
-- url     : https://prove2.me/submissions/b104d390-763e-4b76-b889-2061c74b78e8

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
private theorem piece158_q852_oai : Chunk 3815248852 3815264052 :=
  certify 0x85a2024e76955441bf14090a7a6a2ed429f0bada4810aa40981b87b5b03751c058700cfd914e479c8168bba1bcf5a00f9a10c069bbd72f7496925c81c2021bd1f9cc511850c02daead7ca5d7c9a809129b8f5bcb080d79c500ccf46cf162af707f82032ede43e897e5e5886feec1640dbd58e4a3014405c7d7738c4b5698ff36eb450233030cda627ff05158a078bec49ad143fe4d3f019be3424e8563d6ca3be56ab8186b51571e22a4cdbf8fc030483232e79c9a2814147fddfc0784cc070a9ca19cda0c864dccc9e047fc92b1fe85f49dbc3018e9396ab1968163071e762b802c0d976005d4cb4f62c82daf97ec08f9a7c9a78062848f1c7aab5db3d0265f258b9a208cb1ef50e781c15844170208a3e7c102922305087e7c48314079a01d5001695615c0613040d6635b97a63b1c3949296047360e91b352dc26d4302770fcea86c7f054b3ee9a0790375e2d5c8ef22bf018ca4c9a34567aa661bb3aeb81c3e0136abc841b4eafb37bcb079a0461aaea5816476afb5a7170ef741014d676edbfcfa3aa862b46aa03f764c4ce341d336e9b0970b7ee6625111ba381ebfacb05437d5b53d01621923b5b7580010b68a7813403ba631b7fd34ea6b038906f8fe44b4a9a5811e135f3a820c476dc102025091e93466bb428e92042f4d703eb2048f3b0352495d4e20fe162386381a08beabc79f56603d014c60b4d83befaf70d3fbe980bb5162dd43e20cb87cc45b78edc6aae6bd8e0318910599d97a990f405540c5e2bf51949efa281c4486b3ade10454ec063bdee3615ca2fefd6f0a880bd7a29a97d9b30df05c7b87753171ec940ae781394bc4c51441c162671c0ef76d1329521616e031faaa6f359267762f4934091f29e27e7946ae23558981e6c0feb44b4d008978986657932a8e820332ef90f4de1438d752ed44077a53ae7b43faea75f279dac0033ff494a4e3cd4409119c2f10348986bb117f852cc3b693cfc060a2eca95b1a0de29cad0eae0696f0389a28dc736f5cef4f8773796ade18202bd183cf314f3705845f72364017b729373d9bf1a7d7baeb11eca642c8b50c0856246377e328fa7602eeb41ba92eb43413576d4401edbac68713b99a76c1728b206679bb19c494d030029fccf3e79764caa775b388c0cf9d4101821cfadb0653ccc413ae5fb2066a02295107c6cd3ccfe009d978b3b264528e04eb1aa8bd8ea3c373f0147113d6c5f2ce4b9dab9a0632feede8b7c2ee545e50866dce22a770b9204979b465aea6c127ef96895c27ae4832e9a04fa843f25f1fd64fe51405d22657c092c159c80c52145bb72c896eb45ae54c0c5fb0c2a216929a6ecb57218b03ba3164fc0801afc7acd94679dab791dcb8cd6304652c0a7f0a0c37ef5250fe86032db3003443880bd9164a097740f8b3b86a472ff3175facb38910acdde835c2b009d703b24aa810ce259e30eef0470749c984572bcf02b953d9aff7518abdced7b56c2cd8682d2402beb1936f3ee8bb9a080c04e4a4eb9cd6b5e7b2b54c0252a567e2a76e89c7cc2c97a7ed66533a73a307550345b9c36c08fe61baa7aca89a3a285e608f4b002d1dc6d94935d98c864c97a10194c0ed53c02bed7d367e3f50ae286052725ab83fa0d330184408f58cca143893629a05df6b659d22cfe30147d73162c698b3e5801268a445c976f3e3d0c0788b8a5b82313a8de80ba334d42ee2974d9a6715d50298f01ee31de60db72c5f425151e89e72b2cacd103617b38790d5568aaaeacd7e558aaa170c0274ff6760125349b86d20ceade29b8ed2c0a8a48867e5adb6fea0809b07ad155fb7c66a3154d01828079d0f6ad996ec7a3d8a65309a22729ad3c0cc27875ae265591dbe4eb76f585d11af140c3d34bfa3e94c7096080c8c9f695a38107508e305102ca0a3cbedd885968afa343b12ef3a5816c5009142e91c3a516e5fa12186639f158caebcf01802fea3562a8f586ee38144861186fe6e88f110c0c17a40c591b318747e025c4d976047787b0f495bed700c39dcbcfb40ff9b74b4d8b100c9ac979b5bfad1031ae4375c5770d966aca15d40c5fbafa637b2c0faf8cfe98f25572933a4775a2dadbcec302a80d64e8a934ea263b7ebd6faa3804101e538c44d4d5ad8253dc268644ec0ad6c129ee13432276056b6094f709a1913b02b5b04a7b84d0c89d80ba7b6434d59e316914d351006fe05e2acd09776a211e38f8fab7d2b5dc53c01bf8178ab3425da2ce4c31d75bd2cb6d430368f2ae4eea659728a66b9fdd489943ad140f8fa694be455ab8545e7dd345fa93f01ce3f4f48f48bc66c308fb33a686cbad3c051216c7aa9e5a9a6f43bd2c59e8007e800197fffc7fffa800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3815248852) (instOfNatNat (nat_lit 3815248852))) (@OfNat.ofNat Nat (nat_lit 3815264052) (instOfNatNat (nat_lit 3815264052))) (@OfNat.ofNat Nat (nat_lit 639933419449490077106509328290539154574808402139885855526329894462181907100248855152114450965842982294078006546537110756710680814380219683703469327829264031651138100676865554003988330771456104762204067979547027357887852332047862461347556511233538416126354605657505163659514019187991518176275061127447313203678674738855134819396041655149470516818854573607015053313503748473649879508030670422239814935653756566902332742090069391353295507226398835631320448039780863784914885329502969771483184306757583826866163444445674433370630987383784426663028578447850959674426120781149052532163953307850186349705458042741157011595666712020640682892841853823005544657546829442923181990130400025353167947530996136157419838138640146360589824472274479350038193133358936404887334806193388005417388500519106199753261908063824720592924282516058370620385699097554523043567016740471967542257301811426242578242649854208892685505862891995899712781272786948715570366524500200879153960288389035771222920714126590732022556403067742395638473472592952216291183290745407880585799065979423517380210094691018837347111940809737834741627617983560302614614053922823518315499700007408327877119916628040756688567598110268383393572906931218493946748520814355669252850392371911280275380996809204878275522246710969395140934661765384391371382458187703898533216761349528239320645274014627342799686992799543517360653180604165542715924567473943672995923791920680474586717443596974243831908403663489448189790181612014454774785573901220940709433963722409758843804598299736818351566414133020466510154607209027347984257580300137829495680267606210121709760859643394727003850700294184129886413018854124080978411555162937732718918089027027171182651753681076249376107190431297949925280403247757579647460930897428144686087308571625773594708636292492336216288927130142226532172764752486073100920513489482034464431056923905195412320457784453684163284563336265046537834613926852475041122454782080203866663371540786943699673883935921772638830524216953105616105986375649450667419846844832378007197249978936154311363934834344024454041971803743218993813693687510812247086448150858502894243959976008006621807051138031094417923977230479461487850725816510690649371150596860590784290602905290163864445712647557217931292663266992673128652314565432087113959132126175488671627364755549398116852618826861560670097009218035341615179068457999673457627040121242178903470410944868631908331422690232499273486264938284997232826519206817070733174061192624271187039046337138693857433520323241342400502069352478518673587898784964069453727489881860097173928100477286523812504266817812114459857646299697277419389615704516498055979623215632105478646929107398013521240124974609490066676746459667539032784922752788913242245051941275510207119268186183491693580507665786174065243778268996383640020854220933836442138246798495204330402729172722773107095128202593437735631060050218549286352627791139006247206235446703517556439482617386177841035244317987316969975298834382563064071004937904113640264606140785708549991345264644758341421979116649452169070730266931912613404194777862723708337899090439988197581673634321365121895904095611214361669749286429747325153684294136854915597863540944839606049722508397442983110104847046739701981810751752645611267270835905557419523880501977141820058510405562982594940229054170195501475439340266449685232476767323326619541608580451076667744373792340538151789067347985521977513700410867919631094228141052676773584544128917733973031399832250728759142529975756103567343110175028057244002690719887887911551027051044140301121009760296498032995226364505163391280320311364493441591161933415234378307981809074943092184335874380588199081080582080710433888608215518718000976628777455259439392292444852151106338655074459124805795482818896762553746164629631016391467271995138915870906470946847881380601439292255871885612213581328693953575000549568296042253974604015949364058996621622482880732822572503369435951843461961998175350517796314834827496211237922712073085077496136328111126564356898325900639914427505452535647830016) (instOfNatNat (nat_lit 639933419449490077106509328290539154574808402139885855526329894462181907100248855152114450965842982294078006546537110756710680814380219683703469327829264031651138100676865554003988330771456104762204067979547027357887852332047862461347556511233538416126354605657505163659514019187991518176275061127447313203678674738855134819396041655149470516818854573607015053313503748473649879508030670422239814935653756566902332742090069391353295507226398835631320448039780863784914885329502969771483184306757583826866163444445674433370630987383784426663028578447850959674426120781149052532163953307850186349705458042741157011595666712020640682892841853823005544657546829442923181990130400025353167947530996136157419838138640146360589824472274479350038193133358936404887334806193388005417388500519106199753261908063824720592924282516058370620385699097554523043567016740471967542257301811426242578242649854208892685505862891995899712781272786948715570366524500200879153960288389035771222920714126590732022556403067742395638473472592952216291183290745407880585799065979423517380210094691018837347111940809737834741627617983560302614614053922823518315499700007408327877119916628040756688567598110268383393572906931218493946748520814355669252850392371911280275380996809204878275522246710969395140934661765384391371382458187703898533216761349528239320645274014627342799686992799543517360653180604165542715924567473943672995923791920680474586717443596974243831908403663489448189790181612014454774785573901220940709433963722409758843804598299736818351566414133020466510154607209027347984257580300137829495680267606210121709760859643394727003850700294184129886413018854124080978411555162937732718918089027027171182651753681076249376107190431297949925280403247757579647460930897428144686087308571625773594708636292492336216288927130142226532172764752486073100920513489482034464431056923905195412320457784453684163284563336265046537834613926852475041122454782080203866663371540786943699673883935921772638830524216953105616105986375649450667419846844832378007197249978936154311363934834344024454041971803743218993813693687510812247086448150858502894243959976008006621807051138031094417923977230479461487850725816510690649371150596860590784290602905290163864445712647557217931292663266992673128652314565432087113959132126175488671627364755549398116852618826861560670097009218035341615179068457999673457627040121242178903470410944868631908331422690232499273486264938284997232826519206817070733174061192624271187039046337138693857433520323241342400502069352478518673587898784964069453727489881860097173928100477286523812504266817812114459857646299697277419389615704516498055979623215632105478646929107398013521240124974609490066676746459667539032784922752788913242245051941275510207119268186183491693580507665786174065243778268996383640020854220933836442138246798495204330402729172722773107095128202593437735631060050218549286352627791139006247206235446703517556439482617386177841035244317987316969975298834382563064071004937904113640264606140785708549991345264644758341421979116649452169070730266931912613404194777862723708337899090439988197581673634321365121895904095611214361669749286429747325153684294136854915597863540944839606049722508397442983110104847046739701981810751752645611267270835905557419523880501977141820058510405562982594940229054170195501475439340266449685232476767323326619541608580451076667744373792340538151789067347985521977513700410867919631094228141052676773584544128917733973031399832250728759142529975756103567343110175028057244002690719887887911551027051044140301121009760296498032995226364505163391280320311364493441591161933415234378307981809074943092184335874380588199081080582080710433888608215518718000976628777455259439392292444852151106338655074459124805795482818896762553746164629631016391467271995138915870906470946847881380601439292255871885612213581328693953575000549568296042253974604015949364058996621622482880732822572503369435951843461961998175350517796314834827496211237922712073085077496136328111126564356898325900639914427505452535647830016)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece158_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece158_q852_oai
