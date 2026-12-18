-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece856_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:55:07.1036+00:00
-- url     : https://prove2.me/submissions/7d12d5f5-0918-429a-877b-d7451b1106c8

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
private theorem piece856_q852_oai : Chunk 69009874780 69101615956 :=
  certify 0x60006a00037ffe646d84343527332e580db879574f884a97eb6c903d427b3e9a8e00e905b9201965c155bc77be20cc303a6b21565dfd9da65f80cdf80677ddb2406070c0ce4663a7fd03fd3360806c4880b8a2108f6d30c0800218000c93d23091bf14c34bb259601e376dedc87b4b298a4cb01a5be8fd66b3ef4d8f638081c9e89454b053515b1c0c05e471f169a5bccd58e0416fae1c79c0831711140800208000a30d75c42d0c23d552a6480146b29ec33562ce145c901d7d260aab9d5e156796580d7d007b7cb86ae52c101158ff09f770276759692016b69c1f5ad954a0ed1402447f92afeb954ba8e281058711d47dc4a524f0c07f2a2325b036f887122805e7e09684ed909360c5020007e00020ab0ba91ede5f9e48e1806c9638c108b0f7aff932c019170e901e53683c186014a090873609309c3b5cb009df61853869b75b807b8b296130af999670c08001d8000707e47f6eae0d27d77e01eaee7a31e4128929394b015915ac57e3a460658e38037f0a998768135e2a31c0dc276d5436afd47760018e75a2d41b3e48fec70105a861a8826257cc61804c616a7b69c240cec01948038574bb4ec96081000370000b868b40e007e52b9fe31c03853a98b4d05dc4786280276c8c25beb7f88390c08001a80003f8f4743cff30a162e564802c303a50ac78157429c90353709b0b65c77b5a263812445b6e5c1a074be90c0f083b5b27445e8697e060a9a44937bc368f31140226dcf3df2079a27a38e06ab45d2767649d3cbf0200062000085afe9ff185b86dc3f63802b2ae229dbe11e852c503f11ccea48100871d18a04000b400002e861e843347c4b630bcb03489c05d566ff5578cf920774a9ebb49e110222ac7005f9992e3d4d1746a1e38049b2c5631d600ff2fc0f828eddbc15269a3e081ebb5536ccb8c0979ec50247f283cea1b0e25d8009494fb6aa07587a30c0800157fffe104184224cfe6beaf8600b54ffbe727f1ba3fac70027bbd2179ad1f3e5f8100026ffffb3645d9e2ff2f90db48490292f8c959b48f2507e18060a6a18794234b10ccc900fd6d43bf5347bbcaed658050a33c80ea07c0174f1c02ebcfc846c3892cbb8601c99ba91c4544d527040164e6786a0a5734460804f81dcaa529c1bd2fc0800127fffb02337ad7b88de6c2402480519dcf410a303814f31c0e0a5739e3c583775e8100022ffff2e4badcbdbc95e7ecc9f2c0dcf8d879d59928940f79600cb6fb2184d3bcdc47b240cb8c5e69ad8ebadb6080ab8d72878554d7bafc096a747d3ab10b83de815a5cbf5b6062eafc5c500afd4b48b4e2fee91e1810001effff19a2c61604457c9b04054d0345361033929952e94d65804fe6ea7d52ea932e14500ef489508b737aea182003a919f2d8673be33c47002d1ee93e1c2f46a6e1810001efffeddb42082cf146d7d63b1c0d54d812f2d02419d7ee481a32b33b762825d826c5008c3585dace3127f5de3810001cfffe874a9928b54746aca150cd007ed02eff48d688e5fa381e47dcde42e052dcc6f1c01447867d003eb6f54e2810001afffe653f2a8206976886a7b32c08000d8000a8000d7fffa8000b800098001380011 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 69009874780) (instOfNatNat (nat_lit 69009874780))) (@OfNat.ofNat Nat (nat_lit 69101615956) (instOfNatNat (nat_lit 69101615956))) (@OfNat.ofNat Nat (nat_lit 63779173083413175710520300366533930798339993761824893865182725332386953531838080144587670472539950743963802439351657736849712470990825847223995320519118037932425190272334722803950125896238999854327101057265143220931625288172230029279271882881700115502475593089982264109023239712789714025176532946071588902870491493147494473684117842569050048330376886431328481496920517864680190181518555264473090751258030617539311216727466944419915907094189146858612151053503575413864405107820865718915731446582769651050382148747233153125138209475891539297536492089944935127722810006120209502304254515472971371248054284892570087267917901595000830228219486590985734444221354925334006613390833495770217761110908192043838135673155526090459199583019507462283881040570103191067982202309466175289531330215120068534401815942859740692979005910051176664361234139935890489085175195775832581080187314413965889098828548766034280202408945776938772005238416320639289288514372307776674590171065623456524038448735303025605522854932757049819175080582718144295505047527791888124188169111341696761135214261142768136299482759054606025900965638454577680844043695013597374965725509339913544276032085125067786116831698550809181316602356231840977051843922087516325298138403687797246515360874961290120722989110161492899935562863312168085811902752625625711933649253445299110011856349065283228165293839180155419161157606327441425595427738622399963408256963577376260998380466516709338555489765472705106560653220104772630385741536453617402312680647661055805781473934738555932924528312127813528207015658872859157889650221582053216756779876703491434472699723080954017821868739138991194612147838016835417760146318880019608905188890028640729761823051599974028972469435400272303208068636695449611894940783050714958606940459592041494578006991479760579712975776004493665496792153261771104969015284487124582517642311665205217918547608744806999253282804008283532697545922968630747881656549604226605565654093854164257440539910878431246275447773690819425307131426816712297562334301104844129083372048874466307030428638184255634802624049820941626232084456409429470726579447028355624393897484851579214027852576214126083274222596365553369895101339252605841112707906700958699886806044960992382153136351766276855879897985974927893377045410223883364495934813128792006799421968991388617226833018927897311228880300238787649780167566520936191235082147167373005745700743833064293902476281358548316248581026209962516381326608075938065434214054140662787119828562437757549935241404164392448226890882463549930235237196524346866492576303852161249126676071174639323421935962661834768451875163023472552768072315875374697863776911102611768955870004132007786853629541609289075741326785926538820719288399326961447162425720378691682321) (instOfNatNat (nat_lit 63779173083413175710520300366533930798339993761824893865182725332386953531838080144587670472539950743963802439351657736849712470990825847223995320519118037932425190272334722803950125896238999854327101057265143220931625288172230029279271882881700115502475593089982264109023239712789714025176532946071588902870491493147494473684117842569050048330376886431328481496920517864680190181518555264473090751258030617539311216727466944419915907094189146858612151053503575413864405107820865718915731446582769651050382148747233153125138209475891539297536492089944935127722810006120209502304254515472971371248054284892570087267917901595000830228219486590985734444221354925334006613390833495770217761110908192043838135673155526090459199583019507462283881040570103191067982202309466175289531330215120068534401815942859740692979005910051176664361234139935890489085175195775832581080187314413965889098828548766034280202408945776938772005238416320639289288514372307776674590171065623456524038448735303025605522854932757049819175080582718144295505047527791888124188169111341696761135214261142768136299482759054606025900965638454577680844043695013597374965725509339913544276032085125067786116831698550809181316602356231840977051843922087516325298138403687797246515360874961290120722989110161492899935562863312168085811902752625625711933649253445299110011856349065283228165293839180155419161157606327441425595427738622399963408256963577376260998380466516709338555489765472705106560653220104772630385741536453617402312680647661055805781473934738555932924528312127813528207015658872859157889650221582053216756779876703491434472699723080954017821868739138991194612147838016835417760146318880019608905188890028640729761823051599974028972469435400272303208068636695449611894940783050714958606940459592041494578006991479760579712975776004493665496792153261771104969015284487124582517642311665205217918547608744806999253282804008283532697545922968630747881656549604226605565654093854164257440539910878431246275447773690819425307131426816712297562334301104844129083372048874466307030428638184255634802624049820941626232084456409429470726579447028355624393897484851579214027852576214126083274222596365553369895101339252605841112707906700958699886806044960992382153136351766276855879897985974927893377045410223883364495934813128792006799421968991388617226833018927897311228880300238787649780167566520936191235082147167373005745700743833064293902476281358548316248581026209962516381326608075938065434214054140662787119828562437757549935241404164392448226890882463549930235237196524346866492576303852161249126676071174639323421935962661834768451875163023472552768072315875374697863776911102611768955870004132007786853629541609289075741326785926538820719288399326961447162425720378691682321)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece856_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece856_q852_oai
