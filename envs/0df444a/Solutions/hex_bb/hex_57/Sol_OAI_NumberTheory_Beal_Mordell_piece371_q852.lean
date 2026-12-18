-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece371_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:05.633935+00:00
-- url     : https://prove2.me/submissions/1a76ea0c-e1c9-4c77-b3ba-2654de49ce4d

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
private theorem piece371_q852_oai : Chunk 11632775032 15004200000 :=
  certify 0x32a5518cfb5025d5bb71c0ace651a84f99620619f69e0400c7400bac00ccc00c0400d2400c63ffe63ffe440000bffffc004ac004a40049c004940048c004840047c004740046c004640045c004540044c004440043c004340042c004240041c004140040c00404003fc003f4003ec003e4003dc003d4003cc003c4003bc003b4003ac003a40039c003940038c003840037c003740036c003640035c003540034c003440033c003340032c003240031c003140030c00304002fc002f4002ec002e4002dc002d4002cc002c4002bc002b4002ac002a40029c002940028c002840027c002740026c002640025c002540024c002440023c002340022c002240021c002140020c00204001fc001f4001ec001e4001dc001d4001cc001c4001bc001b4001ac001a40019c001940018c00182863043ec1c6b7e4b54cb0206046157a55d4f04c6f9a03118b961e5aa60e9bd393403c1fc338555db0d70d196040027400170008c47df3f41ff5ec04b0267c1be796a85bef5ba6580995d53c16d73d56f4450013eb58b5d06d531df808b8f2b0f5e07ca49c649031d96a13f95cf871376258060e1740d70caa36efac903555d07732042af83a180a0c056fd75ad7f5c1280fc0960429d12020b4631147444b0207f6a5bb20f371b39e381e7b52fd36cd80664845020018e000b019e568a8d5c32dfd952580fee492df05259d668772c004e681042b18d8c7c064806f0cfa79a11beb1fc10313ab7682eb674bde0a380ed81cdc98ee9c6a504c902208c1277b869a06b820245cb9108ca14eb03c470372fd175af1994568b292044bef65fdf15d3afe3140e030a381946e224750e481000e100054a340972f6f08b189690cd0089fc2e6ddf0c2d6b3238109f8a523edfaf5eb6592c031f9326e2cc6e940ed09605cb5561bee2eb502339240499fb83e34583c1132280b3fcbd2d0f8c3cf32092c079f96b37889ba50f9f8e05477b30cdb4465b03f02fa3c0224f5a42ba35c920585d0101e6d65baa3f00a9615dbae4a710b2e8a034daf129c9021654f73cb00b38995d8f6562138309202dcf46887cd44c19ac30233678e1730a97a5e8c9203e451aa9c719826815f240c15f61b4969bb46a088e0481b834f9f7f4ef43812407f8b871bcd15724ef0a480a0c06a7fcb1557e49931bee4813ce18201fbba2530a44900f322bdd6915477aa18a014a4c295d57f4936bf0386a3d1aab4672d1bc8a0440d88b47fff2bd7bf140800798002819cf3e5a411d05ea2be481d248f47a9e28c040c71c095bb529efde5aefb106480d17319bdffcdc6a375f2c057d033f15f57dc6c2aa4807641be417bdc4b22fc0391a64208e1ebaf02e2480fa98eb09c6cfc3e2fc0832290d45834eb460b8e0384804c7dc46a4cb66c70273eec76de67b88e59a3808e95742f5171e166ff1c08007f800262473b1b5a3d4b47c941960327d2b2c9627c6815a124033c2be98c9e68cbaf5a48121ff829a7c0fcb09af92c080084800758004c8001280003800018000580002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11632775032) (instOfNatNat (nat_lit 11632775032))) (@OfNat.ofNat Nat (nat_lit 15004200000) (instOfNatNat (nat_lit 15004200000))) (@OfNat.ofNat Nat (nat_lit 189611839334477040759726023979942488156015020801489919484795615299980083119393769157143188140897231031326342808160929269300423031162667359717241497209571735981621327065753443777165982915285911952801001915496405128411913831553640737146932183304923594196692850642102126298042886052376603580146039762397426492430273441778406673576688878302379765500107612281419563813792531724954762347299920502858021490071413589603012140738936066579539484085530313605107990237815356896647387641027121210688936166252419928106535633269701685789817772592041104309308429142547832861390442486760348923590077945341328283461463289828526702569631442736776826070657886186302047489742849187819286603928704040387561693386359377775687172680536115501096974817858854457097972560037746805884329112822782694962063778843765907196149595905312159432173937251970080948524556359603529377793606142139144851824608386539139062474869490101696367185384510667720424102334358060387445924423750993526491026967702527504703138419438171690085158120323593980300770256437266304933470696817021185480179351500802452330571664766673943853465229383323889240120681729575751570177544657281154293856081763271462417641756441105401447326723223591464294890483736825627671025781048802261753944092480522790296514656282782409332344523767486071923967081097062598817454196174686735729041651474070631361313399435354636023166892373787515662872136899596276498327701223366747078052469000142425030703548485452081522750449304669708803927515276185251605674649294314781812515548697402167030120142298141496168008425183184976409291296439954033406997208031654973438913237666304057304510772495554433556068381029858928164703748337575882952442571276062519215353658169119858616762435490528804547325985240053302542157160147607139725031807781196474197965532107033293550245080288272408542195254683922576918955492126538841293936488039215846750166829159253657845270746025399051634945036674040267466882229102359132236389341178690975468143604705195005818186439794227367049086914769613245253262051371074072713884958566177151386258454694777190106890446178371967035455993509051566475997694701976146414691257649841377167686133234608288286336470204250670194675678790875142799243546603640667510486550756681794390763803884018378679761794628298702772247764475692280405372805396941898152693766214653744293653999572070680089578492970152426754399843699277539236482819590410715580768039629380573028575382013762898700038202275724860286881478276441910278561580492584321316751489298400533217889491913495953129489497945703011521574469402880344082102582443073809738942274036186127119681510121762083628567122022494158941353257909878786) (instOfNatNat (nat_lit 189611839334477040759726023979942488156015020801489919484795615299980083119393769157143188140897231031326342808160929269300423031162667359717241497209571735981621327065753443777165982915285911952801001915496405128411913831553640737146932183304923594196692850642102126298042886052376603580146039762397426492430273441778406673576688878302379765500107612281419563813792531724954762347299920502858021490071413589603012140738936066579539484085530313605107990237815356896647387641027121210688936166252419928106535633269701685789817772592041104309308429142547832861390442486760348923590077945341328283461463289828526702569631442736776826070657886186302047489742849187819286603928704040387561693386359377775687172680536115501096974817858854457097972560037746805884329112822782694962063778843765907196149595905312159432173937251970080948524556359603529377793606142139144851824608386539139062474869490101696367185384510667720424102334358060387445924423750993526491026967702527504703138419438171690085158120323593980300770256437266304933470696817021185480179351500802452330571664766673943853465229383323889240120681729575751570177544657281154293856081763271462417641756441105401447326723223591464294890483736825627671025781048802261753944092480522790296514656282782409332344523767486071923967081097062598817454196174686735729041651474070631361313399435354636023166892373787515662872136899596276498327701223366747078052469000142425030703548485452081522750449304669708803927515276185251605674649294314781812515548697402167030120142298141496168008425183184976409291296439954033406997208031654973438913237666304057304510772495554433556068381029858928164703748337575882952442571276062519215353658169119858616762435490528804547325985240053302542157160147607139725031807781196474197965532107033293550245080288272408542195254683922576918955492126538841293936488039215846750166829159253657845270746025399051634945036674040267466882229102359132236389341178690975468143604705195005818186439794227367049086914769613245253262051371074072713884958566177151386258454694777190106890446178371967035455993509051566475997694701976146414691257649841377167686133234608288286336470204250670194675678790875142799243546603640667510486550756681794390763803884018378679761794628298702772247764475692280405372805396941898152693766214653744293653999572070680089578492970152426754399843699277539236482819590410715580768039629380573028575382013762898700038202275724860286881478276441910278561580492584321316751489298400533217889491913495953129489497945703011521574469402880344082102582443073809738942274036186127119681510121762083628567122022494158941353257909878786)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece371_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece371_q852_oai
