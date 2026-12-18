-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece300_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:36.864483+00:00
-- url     : https://prove2.me/submissions/96be00bc-be9e-4fed-8ff0-400d550354c9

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
private theorem piece300_q852_oai : Chunk 7721263500 7722456904 :=
  certify 0x60ccf5515fcd5d93f5949a0037ecb18d21c27df58c89bd70373188ca7236ef69e8c75aa2e7ddb5ac3745cb00d62936898cd3d8f01cc5d6b80ec1cf4b83f24b2b8ec274a759bacb0c2fca1818c48b27b8133e4fff0c05060283014181754d2d02d57bd74e7b1c081cb9c3a6265515248606e830a3ce66614a4f854b033df24e1fc342dd67a0190588586c1122e78f2c30f6403651459c9ac9eda79ee8187dbce85c4f61ef2c02c1d41438521c1d4a0814156b15ceaaff4a584500fecdfeec1566f3cf164e51b2067736218295660d3cb2ca35f24d3412873364806fded59eab43964c844dc6d902472520fb7b82169e101d77b11ac6890afc44b00357f71020abaa9c3aee9a019658db90fd441b6eff6821d7626bbb546ef92066991ace4ec6548730401fe5d0bc048d6acd6cd9605ccb9e805f69c6c9bf00828de4d1cdd0824f12639eb802f49c1714c9df34ef857753dea0934e05846580c381b19cf6fd86cec0f69a00cd0c2f922290f9604b1da03baa77a13df0403156dd73e010c3ebc280335b60575b1ff1f353ec3fc2d79f11768fc130a26480f54038acddf02e2ec00fc9d00f9eb1354b883960164190adae017118d56131d700757f0179e788569d1f269a86daccd8400824b008807f63700c2948b7506780f4ab08a899f7b0ee000860003a0032e00031d4d7c7286f80238d1ee5807e8a9414ef96a70e4dc9038342665a43f42b2c459204475727d6be3d21882b24084f0f41515220f2a9416680cad477696a64ade5da4cd01b11b873777219a3678a02273ef6514d9f97816c7020e2862c2d1b49a8e0f920449b2b85f5c0c200b12cb00d548724be868cea77be580e503baf1ec0277ca85c901e857f03aab736509863805e1a2f78e25b1190c7c9017f868c24ae72ba7fd6380da7af45b52111636e31c01e24101c24b23bec018e05850cb8ab6265842a7c700e6a57efd81f598137e3808d42b3a45df6f444831c046bdc5339567f2070c6480cf785b5ff48325a23d72c0821b9eb78a3732f31299603fc9d3b72b6a01b5a3140f8ba4a47a2c0aa2be98e034f140755acdfdedac302446f4c12d5fc15dc73920642c103d9760b95b52c70122688b4b57d726f378a05de893acaae26d69cb14066c88016a8689ea4f98e01cd0e3e1ae311387bb1403e51dbb9db19644c1e280425ec20cb887de70ac500e7a5609a9e5da44a6180d6cc7d4da4905e011c500a896c6e4d5405169820402f2ee11414a90f26c7007cfb88296ea636de98a0131908a7ed042b16671405aa42638d056f5f15e280267f8982d7d44ce4c1012bb446f947624c4d98a06367552556a4e579cc30183db052a97bc418c6180d6965da7a2b06574bc501f33a13c368a5e9af78a042ae28a6a8f8d5199b1402b2fde8555e44c556081e3b9ce78470872bbd01c9da08af49c89ae138a0010868be00fa817ef40c1b5fb84cee3dcf5e8106923b9af625ed58c103f64b804ba3df8185f8067b8dd327ce63a16c103118ef08e2bc7b5b806f739b6681bb8e91c10080ff5a4944dc5fc5f80657580e68e2ec883c1035db02e1193d66057a01ec66aee747983f1ee6cb033d722f3846a96dddf813814ec5d3b48b346fc0da615d0c2273ff0de8068f68324194ced02fc03c907e9a100e13a97e0343308a5474b3b90bf006af8e9694471616aa99205ab668f6e5e4026ef403d3e1074e8e35cd5e807fe9fce55fbebc0688aea0505aba5b5e80792f570026525b1b18c9022742abf65fdb08f7a00bda0c446ae4726bb01b219764ae319d6a0631b4ba826806aae40800cb800408000b8000780002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7721263500) (instOfNatNat (nat_lit 7721263500))) (@OfNat.ofNat Nat (nat_lit 7722456904) (instOfNatNat (nat_lit 7722456904))) (@OfNat.ofNat Nat (nat_lit 5229172273750244379294721064008336743286314635514611104295959000764579897912591508355020272390202045451205901703940722166062896571469207812252115801452807614996576715473568515011046699478452047011486193122858141114575155464112098637822276386233094879511832639901796279242403715083271863998236431439278793931891581368576335069328706342758615962507042447877492259938400764421579507855938950666504539580149957907983748637592966173542619669515525011158337439412881418928938602751062815336110059986116711579597116874077051143668225485422268797641063671816903339852864054576602192824340381333343781948530199665926497358037981947581630655801810767132597431344933219321698223775935193418160270783642965122399619902313639292754028621297161193182823679657614182192922706340296118505123835379774269436990593227692276130696577328071523655040423301356000856545008960122722937747322581249871751891678488029448863655949430364982504614651349507450017041758339738701371867352736143664254360449444623307890805632964057442316453553453038081426046461668335696708259774702886595580871712068731040413445215297515227778003932741590805829887595857157951928264631920153561463598766380654171770333312145690860323481974887643945438608157059175728506328953026439269171765997654500228176693325318772771803040274397732611719330228338737267185290516790460172810655725580170706916303066091328286404412213134771690831611045416476901716442598019182938122221338025840002704210285091952215139462396063826755133163889322960823740048268624213438734880461977698968801969332137561401695555574866998341007348931262640231676595917690067668500905693802127611828199485996634365003975290280456274204409324601006546652306674009069588639090337736782314747208436162223187397367813887349392252598677208259288669221962947888204283825176073250928177779295223258493130623569561136890240334007788919753314845482005600340592955489289406177201414483187857327696179910809801187226724016939826542078467069805638581551999712840242136826938838352255750999449533068835960636258671755457497332091743167776967505975534449406504797426577033881711538540607031670590920093435824607698950346275405299656933998868557433776387891538518763220496563610539846480950587773284797266676029525025489598306687148835495215016904361850506435802780508833342104223568866736199958886208636914546045447655787486269964955712577318902764387723126122575271989817296627994165972558299805022182049099947026776982244595535130172329263318291558099725229383962725106626125872909238018696679722604304507429436400437159895619704892695703670087204088281688565245852190090562252207195927349191084763391416992473445691039146360702355649879784248834641166816256997537601935190856405288671256015054160602719007109764655571088541807677388573437727238662260415584746165117278264886097697892033279935264893849902162713112140133587305108739897574676478637326017706586148423275554136258683270988456949561218032861093688160007852367681116183867034952210258694610740385953972382977718392055746541171506432296856880359097376169317124851290169695474359464739852110869963446329225425767314020360884507531014212357338248250626147752235218136203265) (instOfNatNat (nat_lit 5229172273750244379294721064008336743286314635514611104295959000764579897912591508355020272390202045451205901703940722166062896571469207812252115801452807614996576715473568515011046699478452047011486193122858141114575155464112098637822276386233094879511832639901796279242403715083271863998236431439278793931891581368576335069328706342758615962507042447877492259938400764421579507855938950666504539580149957907983748637592966173542619669515525011158337439412881418928938602751062815336110059986116711579597116874077051143668225485422268797641063671816903339852864054576602192824340381333343781948530199665926497358037981947581630655801810767132597431344933219321698223775935193418160270783642965122399619902313639292754028621297161193182823679657614182192922706340296118505123835379774269436990593227692276130696577328071523655040423301356000856545008960122722937747322581249871751891678488029448863655949430364982504614651349507450017041758339738701371867352736143664254360449444623307890805632964057442316453553453038081426046461668335696708259774702886595580871712068731040413445215297515227778003932741590805829887595857157951928264631920153561463598766380654171770333312145690860323481974887643945438608157059175728506328953026439269171765997654500228176693325318772771803040274397732611719330228338737267185290516790460172810655725580170706916303066091328286404412213134771690831611045416476901716442598019182938122221338025840002704210285091952215139462396063826755133163889322960823740048268624213438734880461977698968801969332137561401695555574866998341007348931262640231676595917690067668500905693802127611828199485996634365003975290280456274204409324601006546652306674009069588639090337736782314747208436162223187397367813887349392252598677208259288669221962947888204283825176073250928177779295223258493130623569561136890240334007788919753314845482005600340592955489289406177201414483187857327696179910809801187226724016939826542078467069805638581551999712840242136826938838352255750999449533068835960636258671755457497332091743167776967505975534449406504797426577033881711538540607031670590920093435824607698950346275405299656933998868557433776387891538518763220496563610539846480950587773284797266676029525025489598306687148835495215016904361850506435802780508833342104223568866736199958886208636914546045447655787486269964955712577318902764387723126122575271989817296627994165972558299805022182049099947026776982244595535130172329263318291558099725229383962725106626125872909238018696679722604304507429436400437159895619704892695703670087204088281688565245852190090562252207195927349191084763391416992473445691039146360702355649879784248834641166816256997537601935190856405288671256015054160602719007109764655571088541807677388573437727238662260415584746165117278264886097697892033279935264893849902162713112140133587305108739897574676478637326017706586148423275554136258683270988456949561218032861093688160007852367681116183867034952210258694610740385953972382977718392055746541171506432296856880359097376169317124851290169695474359464739852110869963446329225425767314020360884507531014212357338248250626147752235218136203265)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece300_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece300_q852_oai
