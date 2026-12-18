-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece493_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:21.596163+00:00
-- url     : https://prove2.me/submissions/3c0ae9f0-25b0-4738-b785-6dfc85032d78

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
private theorem piece493_q852_oai : Chunk 22680300000 22687648604 :=
  certify 0x7bea02fb5545ea81f73f9a07d03da4778b216eabf0316eec5149b5e352b8206a3f9543ce809603ac3036ac3669a89ef31720652cff2668706ba7db1403f3282c168729d0de08181720b025b1fc947c103b14b30f18a40e957a078a5dc652d9a29533f140ca8ed6ed6097402b818e06964cd8ad08b112857c703a83141fd34e0222f78a01eaadff4a01653d18f140c4d82a482581e5b7578e01619fdc0ced7bad42c3027d70f86d6aa9402338a01cd1fbcda49de384971404a0f1f85f3b3e7bde81839fd99bc0396ca9f31c0866791962d48affd638e06795a33db9225ff5393240c45cf9984becd4dcae281bed9c20c6216b52694c900eadeac5501717557820279ab7dcd4bfa62d0fc7030181aef5299f89f5260aac503835fa28ac5d5c60e7d9201254cf7ad837448b3ab24093b91e7d7bc80e176081bf37f70045380b427f1c08002d7fff78004f7fff7cedf8e5c65fc87efd0d9606016458b8e398fc2782f340efd86c637f7130f9c0896013b4e39a5aaa17a8544702b1c5414710c416a08205ddc754f6703024879f4b036e5067ced8712af5de380c6e003eef7fe483c411c0c794a8491a1b515186248181d8a934a494545c90c0fad62117836d37d358607b6fda5cc0f04a12f40c246b2a532402e2f6080171bc06e8d7c42c6fc0d060467ca088451457d8bf039dd8b51f70216aba2181aac5f89e80b3cb8510c0907424b5a04d9ccb7e01e23581778e27efd49c7028a94b5f06fe3181798a064b2f9ad00da56ddcef240a3a60c7218dfd669828e06ad4b0739218ce6d337240661a0d0f6715eca8b86061ed1dbf12d79fe848f24046a01bb5dd176322e6281736ae2ff69cabdf6cc5000a771b23a0a10643b59200ed95483bb1419eb93c70393eac7227c6cedb27e3818f2731fcea12e273d00dc990563c0a29d17ba3811fd7c1a6051fd22f55b2c0f4e4f0558c0c9bcefda9600eef0718cabdc5cb521cb02accfa4d2b867f83181920120e3c5e970fd06353c7039672b1b52c65db8f5e9203c985e500ee6d8d1e33240bd41b134dacba5c9258e00315b1f087a3058ab0b2403d47882652961cb9d86043a584653dab5fb642bcb00f99bc1148bf0663d763806b72f3f2bc6d81a5e924d003705d0f49e1faa02c6381f5bf560b0cf8c3fcfa32c061b7bf48763320a47ce481756bc2152a58a52e78c9009e5ad5979f47eea32181000a4fffed000ab0001d72a65ebba9560a142c50251296356a3e3bf7b61816d7380e96a009c3dcf7cd02cc337c95e9e72ed1ff6580eb4e4818e845e1be8ac901e8867b669b7a8eeb61814db07620504d7693171c0c1cb55096c53ca878d8e03983817e28b0b8b67f140b53c3705585b8ee4e0818d971eda94a0731ddc5030290cff4856d49c7fe381a0c0d4b1b032694439455d8e067adee4462322cac93140c201f9a26776ab65798e04feee3bc6a59deed13140e6dfd73ab5cdfa4e5464818440474f65176d61c2c9030c32a6a9a670cfb44be581907f6667c4ec7f98531c09630d2e5a0291204d8607819b04250b0b74e71c702c2fe61ba69fb7cd2636581e013e3302d8966175dc902e1b5d3536da23d41db6581a44c6c5cd21b6201b31c0c3e149dce823424dd67960003c5efde9c837b844f240800588001a7fff17ffeb80002800008000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22680300000) (instOfNatNat (nat_lit 22680300000))) (@OfNat.ofNat Nat (nat_lit 22687648604) (instOfNatNat (nat_lit 22687648604))) (@OfNat.ofNat Nat (nat_lit 3243690613062872337922071401358462913164989393571863244543383206304870096624611619524475992999742704233100155061628610512732280862623845567390338799407650188410485147488482515039439663979852138605866106400569451427203603213814200646107432340752118388993139491348079698397989453512820905820147499039473049872274605413218608231635672043252941655224338036584425117005527741346127576204429593964659403825241319117874868702698010590794410109542385086818177273487281075860231318889189843358360904153555172858178944533836838539282763149178016650068957798034948418777227817297985240338092062651397649608002920413732502026744804194356965122203550483882891226124546873227057123284502512930566917226622853166282872534055938494037202693049100822593459323719509562241288774282630054608508509938891801773867559489841583334402152491529651530892659699494716566891532838765500476407192702704303745896161729486343509373566181684287603846878262261904001726117318987907992256254127564935672633197580472379628372316330903609920985105313928463327499720447516983310300891247090879160431552704504781186581490792572380663051463996476471744837443802519071144037460985080460971174940323890255652784524450273291332413976056318674135251502547556925491096252615972961894581378587194274146620063224374053450380377721583637843141557119342666884429474557682899319575448295868986008533488366509470348502131672717420470504171462494433481619966958106809968808523229016241635489312084705536103715055686443592657026738677928601430918132816255321787679847781625454634381464577557000508571808108071877938277994417731017761083676959329097968597601245355187559675042768379245284560446431442665325006852359955212341711780557193353948232782781103968108581555685133430837880418884663305993982635193482161972646209595827845277227265540227532120227360602530466089028613840509169241784570258674731569436874695251387597676385461418025609113909828907237322801441907734853487487655172046523586973686491399998887214426495672405594596446849425969562008232162811621090408170117973048859218649269822294579932909523262361747305932438636934093780635599844129426577125541544688421648362573809634342799362570529036839275561745709997084566799658056928447071286347572125311660682300963388865139499381841255410973445692447356286121556614315891171678287882785372535991579032424392425997227379952085028271964285562211679746496283135092622379782397014136468171899965281597311930544402881433538311291758120629657566723356815893520444897965214585502719098453490075399412827510639404373347022683610442078949168062598910046440234252764661401408150034258796916481915236837045437289846935253365838588559745777591896446225955539167873914571236019084148424920733091584325495970325671493000414381389807742413509546462890823630211435507262296280136770551609924634703747528755658787003082266983674382228947856376528924178154836982854270256726671365) (instOfNatNat (nat_lit 3243690613062872337922071401358462913164989393571863244543383206304870096624611619524475992999742704233100155061628610512732280862623845567390338799407650188410485147488482515039439663979852138605866106400569451427203603213814200646107432340752118388993139491348079698397989453512820905820147499039473049872274605413218608231635672043252941655224338036584425117005527741346127576204429593964659403825241319117874868702698010590794410109542385086818177273487281075860231318889189843358360904153555172858178944533836838539282763149178016650068957798034948418777227817297985240338092062651397649608002920413732502026744804194356965122203550483882891226124546873227057123284502512930566917226622853166282872534055938494037202693049100822593459323719509562241288774282630054608508509938891801773867559489841583334402152491529651530892659699494716566891532838765500476407192702704303745896161729486343509373566181684287603846878262261904001726117318987907992256254127564935672633197580472379628372316330903609920985105313928463327499720447516983310300891247090879160431552704504781186581490792572380663051463996476471744837443802519071144037460985080460971174940323890255652784524450273291332413976056318674135251502547556925491096252615972961894581378587194274146620063224374053450380377721583637843141557119342666884429474557682899319575448295868986008533488366509470348502131672717420470504171462494433481619966958106809968808523229016241635489312084705536103715055686443592657026738677928601430918132816255321787679847781625454634381464577557000508571808108071877938277994417731017761083676959329097968597601245355187559675042768379245284560446431442665325006852359955212341711780557193353948232782781103968108581555685133430837880418884663305993982635193482161972646209595827845277227265540227532120227360602530466089028613840509169241784570258674731569436874695251387597676385461418025609113909828907237322801441907734853487487655172046523586973686491399998887214426495672405594596446849425969562008232162811621090408170117973048859218649269822294579932909523262361747305932438636934093780635599844129426577125541544688421648362573809634342799362570529036839275561745709997084566799658056928447071286347572125311660682300963388865139499381841255410973445692447356286121556614315891171678287882785372535991579032424392425997227379952085028271964285562211679746496283135092622379782397014136468171899965281597311930544402881433538311291758120629657566723356815893520444897965214585502719098453490075399412827510639404373347022683610442078949168062598910046440234252764661401408150034258796916481915236837045437289846935253365838588559745777591896446225955539167873914571236019084148424920733091584325495970325671493000414381389807742413509546462890823630211435507262296280136770551609924634703747528755658787003082266983674382228947856376528924178154836982854270256726671365)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece493_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece493_q852_oai
