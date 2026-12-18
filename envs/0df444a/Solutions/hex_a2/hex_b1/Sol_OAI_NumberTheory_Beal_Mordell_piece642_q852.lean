-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece642_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:40.290495+00:00
-- url     : https://prove2.me/submissions/d3acb853-de5d-4911-a044-719f5c15553a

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
private theorem piece642_q852_oai : Chunk 34575459836 34594420904 :=
  certify 0x4f13ecc94ca0ec4f5d8a00d6cadd774493e60104028541d03d10df167a860155ca15346cae2ba3c300fe1803207bcbeacf61810004f0002598d30ca21c9335e930c0ed85bdb51c5c46d76012d71413d1aa9460f7b240275c7216ebd586e0e46480a29c63b796e33a29c1005e223aa14b9864d961801685cb18559b7f316d49005673b17da848585e8592048aabe67baa6414e409e9444b6c79f88d76060eebe17c350ee0ef40274e5729224b74c9f628049d5ddf9788fa58ec02d46316ed51041aa6860131ff3d6a86441aa4c300ae4f386707906f8b8202809cb4fe69a10fdbf00ad8e0e79a3ebad37a0156259b56895bd63e3a0cf008510b9784f774a7971920087142f625bd9481bf02000e200043a7dbf62cde69702622380f8292156edae312d70c05ca5dc68283a617d818e07814b731b810abc4754700b071f3075bfb63027238087c03661b94d71c8c1039f26be181fc7802f82016e4dd39a6b9bc13721b340c4c7aca38266239b7e073ec44bfa8bcba2f10c703656ca5781c61c457a002b77b59127da41b19c4b02000e20003dfd81fec2f8e6e8e360e5804a91d36ee38214d1d71c03e7dcb287b6d362a3b8e010941582620b388b5724b010213c721a4e18a7ee180ed82448a652f1b9e4c5003863ea5a89e037b218a071448f60cf871f473f0362b989dc1a992231f807c35c3d6c122723dcc5029ede8db587d2d2d36180722a46a5d33926783c500eff539e74b02710a7b99a00204fcb925db0bfcefc700c2f3ca814d532697a06ef36587c97eca3bb024de10f6dda29d557a035195bd199edf658c31403fb5a72eaed8a798762805c67d777a4f32b5006504a7479ba3d5b807ee42ce429377edc0f68dc8c3098271a36e281297b737c2709bf8ec0afac64d07d9bf49b3e2811c8b8cb9a530f2dc0800378000d33b553a34e00aea2e27960285606b57e45a0cbf252401d077452e303a0a17e00320dff039330d9a7b14003d6e4ddcf09f337602e20498afadc2cf0491400f0c6a80edefebeaf1c9601f1e135e3bd8bd4e4092869997086533ede806ecc8cb5c86887fbd0038baa160ba8e7fd40fb9a00d02167a6ae5632ee000da0002e309f16b25c44a7b5a9f9a041e8e5cb335ed213cfccb000b387e77bfaad1dd8097c22c376c5619fb4c5034ce868dec6809868ce3803acb5e5120ae0136331c03d84cdd189727d71e0804e89f5ac5a6f5373ec503baea562d22d78a726180c7cce110d75f16c8f0c0e138fbd78eece07fe0802667702435c759bdc10066d5bd99993588a6eff9a0166a93e0aeb5627a16c700036d4df7ef75377207bbe1c16db191ebbb00b77e016cee2759808dd312e0483ea66a70c01f6460cb0036d8d27e0195da053da26a8e2f040506019ada5ac904aaf141804fd3a7a43192dbb8f14180559ee24a5b66b0f9e64b6065b995197ae6e580229f20c50c9bf9c2c100d8b5e4f7cd4265a76a236980728251d28ce0eeb8f2000d60002b96f17396b170e73c05e58033ec1909f16ac31c8fc90021bdcff8846be0f5b8a054a43834fdded0360c303d5e8cb760bc360b72e3811a732ddcc8ac7cf6f0c0aefd9f76c79c8403e0805ed7e4b500a6fd3241008e6fbba43175a4ad8bd0a981425c5ddd963f6738fc90c3504cadb4a16b269e7807fa216ea10228d9eec502000d200023f39e8d7d13391cb678a0303035b607c3908ea87743f9202c05a272ad8c66b672c7031b09289a8c90548276380349cd01f52aa5b53c450386f3a1edbf3e6754f8a0201eb0d79cb2b729631403572bfad56d773ed7e05d983b2f437e3ffbb0253e908ac62c2e457a005d5fc62133b63c1704001bdd9eeaf9c928de81cbbb6c7c815cabb870c02a814dd47bee5da8064e3878dba172ea76dc9000974117964b543b30a381df1a392632a633abd004576b50111909d5ef8bf6980183743ea72a2a6dbe80032800118000e8000580006800048000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34575459836) (instOfNatNat (nat_lit 34575459836))) (@OfNat.ofNat Nat (nat_lit 34594420904) (instOfNatNat (nat_lit 34594420904))) (@OfNat.ofNat Nat (nat_lit 2152215592793148396983819412869188393348444270762115320640637249400200172981577696035087878044251569377930199205934289191617702880805366549377065236187292526581663361078047715175885455881678293322463494569609371060356344238770724531719861100247651259992373840366009189939586397388631441668210342703664447342169104565252186068035105280223079630849201475605065034401909748171779217428073052834958393446174355799511225278046907244424492822371375795740311065206034952931743872357334845163997095708028165326411103568519399806851584974141943469557814771389150217570993240423437856102734269651518415071025538482216640063954264622818722490811406300986110374561455084965722495335755702200634383677446506993344039179976437485441069194587216381378451015756771897582466274985469881586996726219805604500039242618322108548244354960244075423698273798870784942712477638628921140198865235623384875328674224638358642460637406122918558962920100397399013006811341212451695009131166289862028896694603093722635227097717385982206101895596221947193106163435359821850130885536908075795534741140455518921870205514774649840504679357940818443551715541070220611371629209933798446754440914602587359303582743278068133709622358477110845995541824175117406244953072998204684191577900744076921380824185268757951920053400243457856307166725171725656855262243197664436013557404822994477748352519299709039662288731000899752347455661729961991104395884571746382897607947674002631230873136543828892021035094001006014019268276022927442898340686655552700761250582210350388697034723397265670857239609264458854740404275839390500687299559504296021993935827129839249343000679992015830473818732197288783437722197211745216016796892707708668172329856611585601240062121188505370962653655114008958899092157775678536651763734519677419702786995026808782288787925147691499510495840756763121404485248613763991276178014252861729126465027916980074903119766114167722849198012136982404853759036285552943154683785699510770216653676525743607423040442321524720683094872997979708000058441511999675488191807026371673971317284489654599848225570666111146285712976238425331541022236944321467927053538239019477041336438810996085615024356823077467682331393186156543145683287498107540457854492651690677043103261034930283371973854332768323239918039602000597142878784211326950516032648769918131902686736684182321327986437943475654318417108606369368581386459910457667683574772328105440084577018186983867447070236601519888083526323362203914214149290011347344664676281465485437378676715103568136731049713364718502955481761057576400038405808797304858711648184326236414754830479901533037517910186478507241456402142815098771489296706119724566001149242531945034476097037552169847821952301459861139266944057583178466185935645698622265991499174337511985104098071273124719968059290852087505183274888369703075916481400418850405465329922675662516330823503075791804703198443870319505791780543359372884375674957990549169710338262134225995494288741448257304309232782458834933708922200937769473314820030214428362643440963381613539849382012342689538920360336815370834052504525641716658285702561207378262882322124018591982384059922987468895754095745077508335500285263186113122954635278083147309600129283553218417257017414438456266663284723093030928814363942138696343528489366435266139635425022544284925749211450677784574572351860311741400542904988255652191878564004111950067454652466481395662856) (instOfNatNat (nat_lit 2152215592793148396983819412869188393348444270762115320640637249400200172981577696035087878044251569377930199205934289191617702880805366549377065236187292526581663361078047715175885455881678293322463494569609371060356344238770724531719861100247651259992373840366009189939586397388631441668210342703664447342169104565252186068035105280223079630849201475605065034401909748171779217428073052834958393446174355799511225278046907244424492822371375795740311065206034952931743872357334845163997095708028165326411103568519399806851584974141943469557814771389150217570993240423437856102734269651518415071025538482216640063954264622818722490811406300986110374561455084965722495335755702200634383677446506993344039179976437485441069194587216381378451015756771897582466274985469881586996726219805604500039242618322108548244354960244075423698273798870784942712477638628921140198865235623384875328674224638358642460637406122918558962920100397399013006811341212451695009131166289862028896694603093722635227097717385982206101895596221947193106163435359821850130885536908075795534741140455518921870205514774649840504679357940818443551715541070220611371629209933798446754440914602587359303582743278068133709622358477110845995541824175117406244953072998204684191577900744076921380824185268757951920053400243457856307166725171725656855262243197664436013557404822994477748352519299709039662288731000899752347455661729961991104395884571746382897607947674002631230873136543828892021035094001006014019268276022927442898340686655552700761250582210350388697034723397265670857239609264458854740404275839390500687299559504296021993935827129839249343000679992015830473818732197288783437722197211745216016796892707708668172329856611585601240062121188505370962653655114008958899092157775678536651763734519677419702786995026808782288787925147691499510495840756763121404485248613763991276178014252861729126465027916980074903119766114167722849198012136982404853759036285552943154683785699510770216653676525743607423040442321524720683094872997979708000058441511999675488191807026371673971317284489654599848225570666111146285712976238425331541022236944321467927053538239019477041336438810996085615024356823077467682331393186156543145683287498107540457854492651690677043103261034930283371973854332768323239918039602000597142878784211326950516032648769918131902686736684182321327986437943475654318417108606369368581386459910457667683574772328105440084577018186983867447070236601519888083526323362203914214149290011347344664676281465485437378676715103568136731049713364718502955481761057576400038405808797304858711648184326236414754830479901533037517910186478507241456402142815098771489296706119724566001149242531945034476097037552169847821952301459861139266944057583178466185935645698622265991499174337511985104098071273124719968059290852087505183274888369703075916481400418850405465329922675662516330823503075791804703198443870319505791780543359372884375674957990549169710338262134225995494288741448257304309232782458834933708922200937769473314820030214428362643440963381613539849382012342689538920360336815370834052504525641716658285702561207378262882322124018591982384059922987468895754095745077508335500285263186113122954635278083147309600129283553218417257017414438456266663284723093030928814363942138696343528489366435266139635425022544284925749211450677784574572351860311741400542904988255652191878564004111950067454652466481395662856)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece642_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece642_q852_oai
