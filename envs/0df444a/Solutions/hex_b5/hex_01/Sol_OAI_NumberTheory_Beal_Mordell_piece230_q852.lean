-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece230_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:41.943866+00:00
-- url     : https://prove2.me/submissions/eeb4f6d2-8ad5-4a11-a07a-20c00606c3e3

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
private theorem piece230_q852_oai : Chunk 7561354944 7561949480 :=
  certify 0x1d58f4035d15501e928602e654a7cba04e3302e5934533e58495a02a3e79cc3d751050e4efe254c315e05a9e06e7838e0684836dadbeaab73e69bd3e773dcdb98205bb5d56eb0bd02c2f0c180d78509b1bc8c43ee366fe008d8a5cecb0bfb55a37aab3a7b5c0378b48b39e35256de62b35149c0578b7e07140b1a7f12c3f199aa14938ebaf98340a4c8b2842f07d36d2b107c09d274b7d07f6cfe955b2063a8676aedab8e23afdf1f8697af739612061818e26f94ba4f9e76006d6855c6bcc58dd325b74f2f45d09b5f310c76e1c3ecfb1c0ec0d9945e6245dca991b6bfb80fdcd0b714028d896566f85f699e8100046fffff0b1261ed703ad0f174501b7a784963d259b4c8da9a028a1591fc394a4675674b01a4136f95cb60410ba8e5809af353b51ed17cf4bd4901e8016b49ba58f690ff2581e3e7ec67f67fbb8abbc902c068e696cfc899a5576580eabe1dd746e59443d03127a658ef041d0c63a38190816f1924977c2d24b2c0cd1ae1da5ac29bdf3564810f070e299f0649353252c00daf30b81d06317e1c24805942da916d1e316ed3c901e8963f05a9178e887465812172eff4df35e43710c0e8112211fcfd5f5c2ca481c9dd108e895e1732d8c900f1728b7e5720a85dab92032d01186460b676e5c52409454d49afeeb003df48e034f3a3a887696594a3d240cc4ec712edd52d243624812866b5e33f0feb42704901788b6051f1f86a9a169205acc54158b90ee9026b2403f0ca27f3850dbac51e480e23b42611d1824e9df49011a91b7e064d727982238038e84e19ef892b9e151c02978e4fdf0f3d40ee88e02a0b77a3e3c13fc4f408797207bbc73326072a481876b38ace594c116e11c05af496743b006cd49e281a17cf35838822002751c07868308a7de1cfb7bc8e0630dc0af31a3ac8e9fc700a1d97ca0a3ff62edf81897b467f68ab760cfc097114af87b2d6133a8605e5abd638897a034231409eee4f59b9fa7a4cf98e03a1e870c8cb55ac97b4702402e485debd4397c08a06e82e7d4f0709819551408b6a606e999fb91c718e02a9fe605bf742686243021dd95ca5e2fae4c6a8a0444358d23d11bd45a5140a8a26a3aefeb8c9878605c1f7f35b9a4ce2b4d1408fc7cee7e872a99120803266be240d9327ce30c093d847ca373f4b432a28114f6cec4c333043210c0c3ef9e87dee2808e7e05001225be6a76e439040e86ec10bca8eebc1208122a51972e4f406d4d0c0ae57b5f78a8165f87e052c816917c604357bc3035fb0f62cbd5f9bcf8202a9d64bfda210fa23f02993780be3be4a409f8114a4971ec97dd16b90c093369dfac7135da3e081495ff2e7f979aa3cfc0fd0765415047b3d47e01b7513fd3ec898b8e9724094ec2bc6dc6d8c9120802bb6e4423ed94bc1744902c3661e79207e8239820472ec04268bf01a51040dab80307ad960127600bfe61c9657115fef40e1c74bd5a92c30376024257d6b27ebc58ed2d240b947d8d645fce0e76026b78dec5bc4ccb7023d305e7d27646b07a06e6ee5270c736b1cf40cbf1686ae428a165e81a819f96f45e3f08ec0733c184e9ae0b8a7601075eebe7a514b30083af75f3d28a5980998bef42fe0833ec545033601a328887bd1dd80659da8583a038acec083d7fdb6b9d287c760441ddce51eba5cbbb03fc1647dd37961db81c91e5dcfaed881a810c0028ef7b57fa301a80071847958be0adc9410278dc0c68136f29b80a31d5e7e9bda23ab2ab04b5c0a8472f55390c1d5c7be704170bfb0e0f581c5016708be77892ad7f9b9a006b8002209ee00586234f28ee2cbc2ec4674276a380a3216e6494f3e5fbd612d55020f533d75d88059b77398b3a7cce952867f7c4d012355adf63df56f49b2ee2981933a2aad006950dbaabac5ed1bff26a78cff9605d73df4bad2ffea1f040467ced6bdcbfcf7a89b95a607efddb7d558df4d3a800c5800367fff97fff6800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7561354944) (instOfNatNat (nat_lit 7561354944))) (@OfNat.ofNat Nat (nat_lit 7561949480) (instOfNatNat (nat_lit 7561949480))) (@OfNat.ofNat Nat (nat_lit 3271611191421794644204933937160981237157559182767271696490233033983215737093365912065658423575069783653688728080202402100747304226048529583200702076003581412261488090790173739939687370446318265183850087732302553074675065849504593313284081543888774900828579034442909501085045480694853293712360727110157362682154181395182179311784296752389053688739450158221997436329780626070669152641905994245887194014354655840469768036311000196303271641812784087726126466649424278676071623017213212730350841258922864632443688197889143711947622688146297691560648554336770967193826516467546015967363303967146054514063053932445716665361210217407684286193504478783900563201883512486799095779930326874793161178934181410952928043992163296313981125137309015647460733577369092624970848890912577670850666882417815880474746619773985907171903849471214910709055674814902230240933529826874221372027183639791040446583408894771296882092465939987004855717978390353990669649271835623234619325787183458697625411514278143753152653598376921629059138968686773652638265744241592093577614439322584113733229510423506725534612687257600741190438934498679815751181012351106568053231652777515306014075208500135962723872659156843650084220903963284480897977246671361226241940899649311973405063244474881966014467470091543459314577270548895659972846208934682408818777203423941850585093076852963000247640427504230161965553829606252920667888000828987037364801078130940846846953698197581515622099326439232533379543375643300473173802524844178617315539450095751341071209142587342262730979849346701104229997223479407888852371627175077458163354712574816501946969722600179224592172540433479167390778159218042548686945689594484289976371000060992398079566241483765035930996462321682022250219733416242564372471037707730048395227147539465846462757011946485161358743153250946019688697604279902321706318078588973342707916277208349885577274874718569297482633160723135005158677817648907594264894596233196728760341738912649812906515622828113585233095147018906195600263348405595360813757550874557989840625145789302977683880925161411785517308468039742227022198020442881391235982668439422281820141231078453744577750236290407871617743989103726752597336376318374780180442487193444830910302754539997073174441664397212128295425870652743498179194141347550283094808248042462545427442186313099446772254426491439200215847735050120975636509234696242228926114532083339792199047496235866431390005975725745896505656756378241763671537573416842087079289886277337400174824018212099739370799457664640022237739677309106230344761431761775831709265724696767006738540646628895661321295154028564393897724725724219852119025130846262771999441151160141004016643856083206451842025545060626842186562777607925644296522482422397430342309483610773182997787969504860016575742567480596824789553076339433770702485241594977447361007575765871911586943472985922716846790461836491435595863661836316025106630376938599751165480394676745355986738352546017636690500075172313838249605998381968823512937427055173940820698780949108970466435165838796069794375189113273157141236390774200372492140773898466657893691047789954209585776535419185415489360242292035116741962082715917387141428000516300593156497497046091889433982920401017274393664968829742282272188166298365026935542561534892995115946816532242189403849011402567518159333083096029776522686397044424276756423287718786478722960861380991575941117345167715903995905) (instOfNatNat (nat_lit 3271611191421794644204933937160981237157559182767271696490233033983215737093365912065658423575069783653688728080202402100747304226048529583200702076003581412261488090790173739939687370446318265183850087732302553074675065849504593313284081543888774900828579034442909501085045480694853293712360727110157362682154181395182179311784296752389053688739450158221997436329780626070669152641905994245887194014354655840469768036311000196303271641812784087726126466649424278676071623017213212730350841258922864632443688197889143711947622688146297691560648554336770967193826516467546015967363303967146054514063053932445716665361210217407684286193504478783900563201883512486799095779930326874793161178934181410952928043992163296313981125137309015647460733577369092624970848890912577670850666882417815880474746619773985907171903849471214910709055674814902230240933529826874221372027183639791040446583408894771296882092465939987004855717978390353990669649271835623234619325787183458697625411514278143753152653598376921629059138968686773652638265744241592093577614439322584113733229510423506725534612687257600741190438934498679815751181012351106568053231652777515306014075208500135962723872659156843650084220903963284480897977246671361226241940899649311973405063244474881966014467470091543459314577270548895659972846208934682408818777203423941850585093076852963000247640427504230161965553829606252920667888000828987037364801078130940846846953698197581515622099326439232533379543375643300473173802524844178617315539450095751341071209142587342262730979849346701104229997223479407888852371627175077458163354712574816501946969722600179224592172540433479167390778159218042548686945689594484289976371000060992398079566241483765035930996462321682022250219733416242564372471037707730048395227147539465846462757011946485161358743153250946019688697604279902321706318078588973342707916277208349885577274874718569297482633160723135005158677817648907594264894596233196728760341738912649812906515622828113585233095147018906195600263348405595360813757550874557989840625145789302977683880925161411785517308468039742227022198020442881391235982668439422281820141231078453744577750236290407871617743989103726752597336376318374780180442487193444830910302754539997073174441664397212128295425870652743498179194141347550283094808248042462545427442186313099446772254426491439200215847735050120975636509234696242228926114532083339792199047496235866431390005975725745896505656756378241763671537573416842087079289886277337400174824018212099739370799457664640022237739677309106230344761431761775831709265724696767006738540646628895661321295154028564393897724725724219852119025130846262771999441151160141004016643856083206451842025545060626842186562777607925644296522482422397430342309483610773182997787969504860016575742567480596824789553076339433770702485241594977447361007575765871911586943472985922716846790461836491435595863661836316025106630376938599751165480394676745355986738352546017636690500075172313838249605998381968823512937427055173940820698780949108970466435165838796069794375189113273157141236390774200372492140773898466657893691047789954209585776535419185415489360242292035116741962082715917387141428000516300593156497497046091889433982920401017274393664968829742282272188166298365026935542561534892995115946816532242189403849011402567518159333083096029776522686397044424276756423287718786478722960861380991575941117345167715903995905)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece230_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece230_q852_oai
