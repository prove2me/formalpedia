-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece220_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:31.09867+00:00
-- url     : https://prove2.me/submissions/fb91ef0d-5aa1-4cb0-85fb-062665e894fd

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
private theorem piece220_q852_oai : Chunk 7555360368 7555960584 :=
  certify 0x16036cb6dc59e06bd1394b0ec8023dcd7e536bc5b4f9eec5853839b32e720304eea835357b49c49ea5d302cd4764f3cb3c71b7569524bfffd912ef67ec90191d36068d30d8b4fa8a064258e3b5699a4d370e91c0f0844c4236b86055ac7124a1cc21b946504f853f4033fb51d2a3f20574af7bcdff0bc52b883701340a2aa0b926b3b8da6f63ab58b87a13f94a7c502f78d138e737c19013dde7c8330c8af6f53b947ce0b2a64ee2640b7b42797b559c6a815d5481b2b605c4dbbb31b33a7bd6dfd9ba6ee1baccc2c646d6c9d3079ae8f4eac601a0694c75bd30c565804ae0657df1ddba6f48ee3db5f5d4e43566e5d9536c68c0324e641c0c38c7f3ad816c6051549920fbb812d85b3dae05feb90611a549b6bafa6adde63b122b75d84d9203889249f1aa79f4e4060ce14f5d8744a50558e0365a52f524d5cb4bb03980c53cd2f4d4507a053cb6e84caa61130bf032c61e1059b9b672df81ebe7fed4bb6f64aec0945530161c2cb5176a24808aee338eb226ea8bd021238434b9d3a3bdd2d19a05089f307e6a952723f03281e9b8ad0dadd5d80965b6e431fad16cafc0a9245b6f62d723a0f8607e7b017f02d9ab63b00f7d4f7eb6ba6cb118205cab733fd093e36aac303d69bb9a54a046a2b8205c56b14a774015a8d43021ba74696a13c68d9f805e9d78db8ca9d34c30c0cc92e59e0edaf07be08117c665b65bce1ee570c045c95f2c60962db8b8601184a42964830c6d0c3032bfcc7651b02921ba18130f0a9ec21fc00f9cc500d2998869c0a49b7821803fdd99e184ef73efc1011ae1383d4bf4754b8201f59d484a9226da57040209d1092455b0c4a686058fb1e8b9c080091cc300e8f2d9c5a3ffd9e52181000f2fffffc8fa5cd872cbdec60450243e86261de8164258ca9a0540ecf4a7f86d151fce93407406f49e4ffb44b48f49604c1a2f65cbb2432fdc51340a78e8c902ff3c10217d9607114080d938f96ec251405da934e5c70270f9e4e4811f3e59346cdd0914a45022ff04ace7545461f5899a009d86517f7ee952e3f0350e36dcf935afc808204ab0439543945edaab95340169d723d908bd2fb0c8e0756890a7f4e9c718b73240eebe572cf0749d09d68e05ca212feee815e720d7240c94249ebd6be9660295c59eb665f7cf490406ad863d98ebeab3b1e248135903178c944261050c0159b448c392fb658b88e041c253c07b0d6542a4301c71acb9b0fedbac28206a9cfa6a4246cbf2f40e48548ac14bf189c808e05dcd2a889e4742d92c47035ac82cfa6c370bb252380be25f6fc72d9315d1b1c0ac09794165dc0e0ec5e4806a6eeba183d88fc770c0afc038e69d16c56f108e058b44bddbfd68ae3fec700cbb0bb39d46732eca8a04918fe193ca901a4ca4703738aea6680e476de28a04d9aea043cb4f159c43022217e2e142f5123cf8a054299b93f588882c1430250cf5565e47a478858a07ac9e05be9b4aae4ac3031655664dcbf5c301f8a0758aa9a8629906da50405a92c5a9eb67205f2860734e1887b4cbd51f2c301a4ab760b6212e27c820555c3581b7f1ed49943001eb854aec1eedce7a06dc323c78a64d867f04084cdb731f098e0af208075bf63234f0ed2b9023ce2b4048e3f4e085f26781047266ef99f34b75c103060b104d671073a6c09205a16f2f1ede90a063ec9340ab581aed579a7db16080cafe161a8f7f05ea69d2c0ab317773d671a3d07e06dbc68afc90a6a0a3f0269e7ebfd13700c0b82066c98aecc6885cbd3f01c126593192874bcbc59206e5f95a0ed6f5443431240e1d5092ff7bebae1e815fc7ca9539fa74528b1c0a4346ffb1e4a3f4770a9606457d0ff38d1e64e40aa82c31eb987d7c76070f2bc93c398476e409441299641ce62a76053f5e02908d32c40800e2800807ffef7ffec800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7555360368) (instOfNatNat (nat_lit 7555360368))) (@OfNat.ofNat Nat (nat_lit 7555960584) (instOfNatNat (nat_lit 7555960584))) (@OfNat.ofNat Nat (nat_lit 19275201860926350567157796056070969910248576682868487014144930636505214369204237564915157090422668836245878530810530554981352342591076828984627923948087455526020763922564192256660030179366767310052973801464137588332466394980192669568985193784907399419102100351617452519553860234792871543821500052023134954924529259380907056152106322633476310031007535062133548156165821608467846209914159049962564441621309904344295521047401703880657961693845177983035716117457885278327656211233710979589064793335129925602241035676238878794319992058214336975769527100223860832573396736218359040420100853201979337876376703425076506862417784005408772256875505721786177003259621045840118338150682086964839023098050074869096771257182920554381386708450561212060099873607181285694864803247048349265143348287563039800635644254640609627519584738704965234493942920470781554952508690276803046773943309315532559655491109260195837594464099825712147881866663643996046644147528513733565576143480415137260831842204971937663146115221034744776102497614771575105080087109338428137921913616747161525200272782331272394824974590326342909313921008462708419833587662380326593871034513306309514090962023663753625218049297498413580228344450047268807551131063022498219721299926989857361241652432829602783590290360844491338702109620880247409592359715232916300691998362412895528134866450139373956519095121773305280758841623200922250646893567137940045948754778165890863739762533689524837829804101686467467165457579767093758350711288792939800036733400915419605227358620507901539189651222169175860139886767041523670544155957167963163980447520470093425983186082161341610674883632988002933194507628742874594224987099675363052441103824132110130320873326240307595789480151632765322284162790211078594099047487376217483630333924245387394512619889190605245585176624828649218027590542026914142927802769070955815932453204952333745054495001869519616933611037497002051092490784495178919828518104539708373955929772989979187957980606816443573900039198391825563809567887075868945643111324938513103653064679614380290761855858570354800888203615213334461967710566980612616822054510111316614969457186574358799596439050326585002886021660442717747559437437650307408658889605263143008800412542151586748397917693870784381578217851509702360330059402731156876927271378814636760366216912637622656225678267729418057041801006011331624430687511823866127117038721907130239385897342645756306752220049818900357427908732080042313330495080729679822568473436495826024669151370533763431211518443357169640612358172947562115588945246747551628670737914312822764765804168995624839502663120360581785351180866794449493652088365499715215711004637778936570491118035445345821805091364852197508277884662047329030510226699283396642753732797686510591038099915160562054926794584695664384817427597979084607785020681650597220620249374272434561991028154563600572283604958534516360155042898854850149248236605473221887148573866197916816346942617028851516024547605643047713455298757478125129182912900558229034572646999546601025927832002302360983437041412389118649900350538244274145136483566139989717501280272315245729027726599940808938864918575524917217168879611384655286905453969048170569071271784296814631354665521867600018960895288770618954520599365378802784609903061315947038911687566475832373406549781687950386921473) (instOfNatNat (nat_lit 19275201860926350567157796056070969910248576682868487014144930636505214369204237564915157090422668836245878530810530554981352342591076828984627923948087455526020763922564192256660030179366767310052973801464137588332466394980192669568985193784907399419102100351617452519553860234792871543821500052023134954924529259380907056152106322633476310031007535062133548156165821608467846209914159049962564441621309904344295521047401703880657961693845177983035716117457885278327656211233710979589064793335129925602241035676238878794319992058214336975769527100223860832573396736218359040420100853201979337876376703425076506862417784005408772256875505721786177003259621045840118338150682086964839023098050074869096771257182920554381386708450561212060099873607181285694864803247048349265143348287563039800635644254640609627519584738704965234493942920470781554952508690276803046773943309315532559655491109260195837594464099825712147881866663643996046644147528513733565576143480415137260831842204971937663146115221034744776102497614771575105080087109338428137921913616747161525200272782331272394824974590326342909313921008462708419833587662380326593871034513306309514090962023663753625218049297498413580228344450047268807551131063022498219721299926989857361241652432829602783590290360844491338702109620880247409592359715232916300691998362412895528134866450139373956519095121773305280758841623200922250646893567137940045948754778165890863739762533689524837829804101686467467165457579767093758350711288792939800036733400915419605227358620507901539189651222169175860139886767041523670544155957167963163980447520470093425983186082161341610674883632988002933194507628742874594224987099675363052441103824132110130320873326240307595789480151632765322284162790211078594099047487376217483630333924245387394512619889190605245585176624828649218027590542026914142927802769070955815932453204952333745054495001869519616933611037497002051092490784495178919828518104539708373955929772989979187957980606816443573900039198391825563809567887075868945643111324938513103653064679614380290761855858570354800888203615213334461967710566980612616822054510111316614969457186574358799596439050326585002886021660442717747559437437650307408658889605263143008800412542151586748397917693870784381578217851509702360330059402731156876927271378814636760366216912637622656225678267729418057041801006011331624430687511823866127117038721907130239385897342645756306752220049818900357427908732080042313330495080729679822568473436495826024669151370533763431211518443357169640612358172947562115588945246747551628670737914312822764765804168995624839502663120360581785351180866794449493652088365499715215711004637778936570491118035445345821805091364852197508277884662047329030510226699283396642753732797686510591038099915160562054926794584695664384817427597979084607785020681650597220620249374272434561991028154563600572283604958534516360155042898854850149248236605473221887148573866197916816346942617028851516024547605643047713455298757478125129182912900558229034572646999546601025927832002302360983437041412389118649900350538244274145136483566139989717501280272315245729027726599940808938864918575524917217168879611384655286905453969048170569071271784296814631354665521867600018960895288770618954520599365378802784609903061315947038911687566475832373406549781687950386921473)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece220_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece220_q852_oai
