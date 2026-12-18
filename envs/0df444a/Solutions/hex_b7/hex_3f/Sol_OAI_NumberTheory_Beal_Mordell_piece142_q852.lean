-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece142_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:34.523898+00:00
-- url     : https://prove2.me/submissions/df8709df-e310-490a-9885-23ccc9d0d1aa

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
private theorem piece142_q852_oai : Chunk 3811650928 3811932328 :=
  certify 0x30000cfffff9f567ea851b8faf5d9490202fdf2f33d83df911439a06bb709eb2fa8ebcd7e14b022b2447f0f9914e5fe59204725a16ac7ff3993326d3409c9ca551d28a85d41979606ab20a69a7bc249c69d240b0f67e31a6cb20f9ab64804091b89e537dbed25f4901fbbabba95a833ece8b2580817d2c727a5a9f2cf4501c91e806478f513300e25811305c7123dae019fcb4902398a26e6c4da814edb39a049bb31f50f64e53a2594b025ba19331aa52aeca47e581408c16b09f2830bc24d2c0a3ed502eee67ee4de4996042129e7fb67e52f7605240973fa2f28660cffacb89604ea07b6e566547bfbf5240b7d310e1bd7c006ccfa4812836ae28ba99303a39490357655ea2d756fe84d238135a41e52dcdbfb65fd49020b0e476fb831b0c38c92062f31d93b5d6e3e53f0387110ef5669f523ca1810715b70178bdf122ff4901b805821867d0d82bda381c4a79f244e84140a30c08c74fa507d00b9be49a481bfaaac0c10afce658c501e517a350caf1ec9068a03e698779a8b06d14bf1409c42d1971d117cd36a8e04f3c9834a4ed28c5f7c702dcb7e932fff103bda8a0520bb716aafd20433f140683d62b79abce6f9e81d7d579bb63028c3741016db8ce77703a9799f8109cca834b5ff7f488c501b6f6296bf3015f63a18151784cad7c56a579b0c0361bddbfb4606c527e0528aee2963c0d43a10408edc710ef443ed9c80597903801b888db901b50ee68fed27f1e7a0330272f46d4a31f17040a4eccca7a58ad9ce7e0727229c6ce1d2f172e44b031a5be1ae30621648f4a580c0b91b6785cf9183d01817236cf0b9f2307a04343d7f09ec319f70b514f021576c5233e0f5a10a4aa7814f6d7a309f798bc91714d02853f90837b09bcce82055663492a3a2d5a1d85b34098a886c5f28f488b7e0696f93f2475e498b43b4b02428c79676fa43909f81a01577d7aa93093d41031c03f896bd761a48e39206f98a8d3dbfffceddf4702219cfd4683fedfe9f81425651945c48503f2672c0b07b06085d522084a2a48144954dfad464c10d2b72c02807f12d08e7f660549b36c33745bf443752409fe5f5ccf77c449c812bb8959f5ce4424eae52c09cecf86fc3ff0079e815e15dae03f4299d8f94902e355ea5bc7b8bf9d8137c4db313d54ff01b649021419017fdf359da5a18176525851f2fa74b2911c0462d211dda07689c8142c9982379f73e57351c0a70de1ef7c86aa7bc18e050e2d46bbcb5ee470d1406dee1402dd798de49f42feae04a44a379085b7cd3f8dc4cd40d8b564ad728e037221d6281672b9bcbe33b8db03b16c068c8196869fd71dfeccc3fb704cf3f5cf02842ac99acf219ad8e8a03697d1d908ccf3be8c9ee2d7023b16e9f8910629b7c410633c4b67a34f99f490253effd87b8dc93f5a18120ea4429067a88c0a14cd0283e3e7871b4e9d5df805ca3a1b797f3ae940749032e20607e7c4ff9b80c47e6a47c7f2ff2f3a753c0a36cd77be696126ddc1ed672dbd0cff0adb9cb0270d010719b3f7b818206dab312974ac17c150401605fb36c7fdc9a812538596f392efa3fef4902ac9e2fafc37ef097a03540e798d4b66d76aa3ae530259f0515fb19f61e55dbdfb3e6ba8d77b2d240957971598adaffd67e0345b25c50f7087064a05d440e15320a78cd1986da6462a8fd3e09f2cd31b3c0a241cd77ed05af71e080d3db98a3e705bd7dcf1509b6c0bf6d20724a9998f75fb38591171473ecd020c85440a3b158f4c4bed86ccd84079deec25ad93450286f90af6cefa966c28a0361c1736455348bdab9f00d5b028329f2184ecc329d7ed0060157bb8eabbe54453c0a45eb1e396e4665a548c0879b382d1093c301a36ddefef380062619b4a205950d3b2eb3b54ee3b8019b800937fff17ffee800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3811650928) (instOfNatNat (nat_lit 3811650928))) (@OfNat.ofNat Nat (nat_lit 3811932328) (instOfNatNat (nat_lit 3811932328))) (@OfNat.ofNat Nat (nat_lit 142401832723296746234691930568846814512138214973654966538809599776382796282013410119631405743177452640180558180756735178688027357392100857662716103935807708368393153478915230649387460771716089412835908216655985821245453549546800615869121220814638338972403988242590851624205067633269595792890926836159253861123496915962014438230718366284810677880653635347465930768124340992492317189663726055376544555872641974469797448688295915332093520933528377641813026233536994297052881108982957870360828025715550424621033700442652108133058679256242738607550598940912335682498828838622562328150581969210991007332041583147475304825928837720289350223583232391017094311226804531410115459020532057299731871061642949624644075712903459323131186031305236090605810343669162905108491062915203714101799363633118224217180471551416724305127257979152447390181504182394170881960802247611235630139683255964354094254821270973403466401246267645546893524327488725478692313400908649067322243135790278076063813875830590012085105732485130954082538233039582445208434363706012139470018952554706936626208082348964628648876474274041806300127292213307999858792276888010770140818771730722558837504741385977123410324424688754524127066642314109185777784239081888373404787883714246106216690417260692098733683605039447651984468226714097805201422256410060648776496215026992238206269859612588279498485505395878976244040391950425045622076539260398119769261707111841000168291057615371424865125141677571536943637592694664461452100784453739404832268128020499773728586990980348587414731969062983795200782437646141545156040947309158885717143185329443529930415033830515886584791104952048365077678761789265374835990615431191947409411975748670569002894853870110524472139158456190079344994422306407023731841938577213121754865274029442794552604430803378359954894359462464910287027242967873435222227257876015321888956708882906337500351067758183410315327849818078923505117670827472300802109586009232150014484919532125595401790026378246612939888178431748950312935599306308186514852088096842769385738920456949602420663100976582828547216154194613476958983499275798627520842774666728970839775484990077476222142732079369018473684119977553454233655945928099255017425271011627997936128900080478465763882586566382745585818310425761446092748755829743465102738259360629797538312868394394211118283802276320619099443893217651158834235090243177737869856073640187937477680260286082981437286564237828555942562711736106413750519548747778843499545549214916552655261660806025528552330865435423421676197705452665902753168385182565117436433543261841829658521693941242112319421252197197619222154983922222191510724804479557997835611751551600895893767072502007137071207773256787786610668261848525531226093133416612983163592218273183481257794169689450492997259742618051528683841533797840740733011559080793526182205837783711352984519772345957220888087897065316996638026327669827200046436781385027642545767411601181895550408130135150044331135879296897683762098991686858945412108102744716256802955793540090731171986166392536340612919268050465375931399026263389972100866024567428537317579674842369598457238545597369947502343481457030748400981016249909132633853475140167761872821814276139625077108363098122976440930953619392145430824129308417659329735203781856519662567253976732752412672) (instOfNatNat (nat_lit 142401832723296746234691930568846814512138214973654966538809599776382796282013410119631405743177452640180558180756735178688027357392100857662716103935807708368393153478915230649387460771716089412835908216655985821245453549546800615869121220814638338972403988242590851624205067633269595792890926836159253861123496915962014438230718366284810677880653635347465930768124340992492317189663726055376544555872641974469797448688295915332093520933528377641813026233536994297052881108982957870360828025715550424621033700442652108133058679256242738607550598940912335682498828838622562328150581969210991007332041583147475304825928837720289350223583232391017094311226804531410115459020532057299731871061642949624644075712903459323131186031305236090605810343669162905108491062915203714101799363633118224217180471551416724305127257979152447390181504182394170881960802247611235630139683255964354094254821270973403466401246267645546893524327488725478692313400908649067322243135790278076063813875830590012085105732485130954082538233039582445208434363706012139470018952554706936626208082348964628648876474274041806300127292213307999858792276888010770140818771730722558837504741385977123410324424688754524127066642314109185777784239081888373404787883714246106216690417260692098733683605039447651984468226714097805201422256410060648776496215026992238206269859612588279498485505395878976244040391950425045622076539260398119769261707111841000168291057615371424865125141677571536943637592694664461452100784453739404832268128020499773728586990980348587414731969062983795200782437646141545156040947309158885717143185329443529930415033830515886584791104952048365077678761789265374835990615431191947409411975748670569002894853870110524472139158456190079344994422306407023731841938577213121754865274029442794552604430803378359954894359462464910287027242967873435222227257876015321888956708882906337500351067758183410315327849818078923505117670827472300802109586009232150014484919532125595401790026378246612939888178431748950312935599306308186514852088096842769385738920456949602420663100976582828547216154194613476958983499275798627520842774666728970839775484990077476222142732079369018473684119977553454233655945928099255017425271011627997936128900080478465763882586566382745585818310425761446092748755829743465102738259360629797538312868394394211118283802276320619099443893217651158834235090243177737869856073640187937477680260286082981437286564237828555942562711736106413750519548747778843499545549214916552655261660806025528552330865435423421676197705452665902753168385182565117436433543261841829658521693941242112319421252197197619222154983922222191510724804479557997835611751551600895893767072502007137071207773256787786610668261848525531226093133416612983163592218273183481257794169689450492997259742618051528683841533797840740733011559080793526182205837783711352984519772345957220888087897065316996638026327669827200046436781385027642545767411601181895550408130135150044331135879296897683762098991686858945412108102744716256802955793540090731171986166392536340612919268050465375931399026263389972100866024567428537317579674842369598457238545597369947502343481457030748400981016249909132633853475140167761872821814276139625077108363098122976440930953619392145430824129308417659329735203781856519662567253976732752412672)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece142_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece142_q852_oai
