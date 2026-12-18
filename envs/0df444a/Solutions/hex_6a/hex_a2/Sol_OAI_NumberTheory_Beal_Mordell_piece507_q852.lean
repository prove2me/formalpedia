-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece507_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:02.278043+00:00
-- url     : https://prove2.me/submissions/8fb0a842-bf86-4ce0-be81-90ab52216d38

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
private theorem piece507_q852_oai : Chunk 22854742632 22860151420 :=
  certify 0xf4dad77a51e52b12f40e9b5aef4a3ca5625e805fe97e4e9d00b40c79f2c0d25ca0347bd7d65c303019df9af84853670000effff8b9a3a5b0bebc7e0076c9030e2018e67850134ecee580209d3fabd3f5900a5c5011baa481a5b2a88033792073c8fda48c47de0bab9240bfd6ba5a99e71ea6aa8e070b3d6aae784e1fdaf1408f37cda8a84fbdf3f8602ea0aff2502789b9bf03f2c02647829c60d4820753d3e785c4fad08bf01be5bc5f8fd44d9085a09a067a5c6f730259909d45cb02e47a787bea65239ca8a04e674f03361224ebb0155216a67e69c108918a012c296325f7d79f3b02aae4c4aff6e16f71c4b9a00874160af7bfc5d04adcfd300092fb1e35f2d669efb518caa4de37c1bdc724026a7655e513922a21e7636a818a526208b08efb4f141b1a5e79efec8296180765929ec10e60c33d3ec45501f83b436657e0edb7e34bdfea1ef05cf41f9b2c03ab5ea92b92bd86de210e3ee1b013f96fc0c2471577428c91a17e073bfa3fdbf475f55d7233f50b1db0828203095ff0973d212870e3f3378b2a7b145c55004f45c48125377d5833865f2f3588b0bfd3902ab5d5a6915f90844bc3510b9f70116ed25b6c62a944013d17120494dc4001ebfffdf8c9a0c86e37612206fcb03b87cd8dcd69f160b023807fe24409ae0a6e78b0c09f7ee42c9ee0214fbbb9604fb19ee07cf6d061754701cdc4bf2198264324ed9204ce546d49b690b782d1406cae13bc7e89eb70146480b8ae4bcbe0d678dcf0c06e1db72b638bbc1758606d35665af32fcdc73040ccb10aa8f8de0370078e009b11ce2f3a15e9333140e3dee5aea898a4695a2807ee089bc2b0218dc0394b4e9587b9a5267860282e0bcf73da996b50409cb0feaef92a1680a8604206077eecddc3ae402824882db22229eb6080a977dcb316f22a46fc04cfc29973ed40c4de80cd38f23993555e27c10345f172d41b74765d807674108a126cf5600772c0dbb2d97de46d539de813461e9995d3af1dfe71c0d56c79fb0f77d88061be8e01515b5031f2c90300696038bf3ecc7c68a02277540ad9226b6e403bcd0a8a648be02eb6281d8ed481e37346cc04805089ae1ec3eb62d294aac80716162b63e9a0b4ff2e006dc34c8edf286b86781ad2cc74bffd81844c1010cce32b90325139198eba207dc868395dad3eb6f363fbbff830651c40a825818d392b7f1ffd38b2c10101e4dff07301beed5f92023f73ae40920aeeb159bba5bd350c29a6965819ea6aae1bd218edc0240fc1d3f1da7efad7c99e071ba5dd91022b39b088ee4b3c3ce2d656281979b091d91fa078bd03580616b392aff0a8b8a00088988c7485aeee40cc0ee1f398d28537fe28196a942b1b574ec6761ccc2d515ec130e1ae4a1cfd8b58f23bcfdb1e7181f5f974f0166f1a923da55722e001a89ea405f60a31c0df2e598890ef88ea486c22a04cf4eaca687a470c7e27a49c6294c3d3b6ecb9e55be9819c09bf3e4310b0ebb06faa8df0e21459618123fd21ccb291662ec0fb5469cf1749b5104c4e63bd657f289629e07bd454ea1d150d5e472304624e996013bb14ee79d87b2de000f1fffeb6c3c5ca14ac8006e87e580ebe34fd33906e3f913c90303e1c48912a512657992066336760c4e3d568cb9240ed17775ad1f063c718601f56a092037461363c300e22a65733d23004958a00ec1b545672c8c5ae43023e43f2e68bf436a661807977da7ea579ed23d03e7e5f5daaa38d283fd19a07394f2eac884c4e7bf01f6059f1926750c1d819fd7b0fe92816f1a4c50062b078839d405981a601a16721a21feec03ffd45b44a8e7fd40fb96076adabfa6ae5632ece45e7eb1a362dc43e89207a6059904ec45626f40e1ca8bcd155ef2b21f1a0a7103b16f418c0f6e9bdf35eb469b8a54d490a988477e3ea818ec4554a5f91eb4ea238fe29d94e2e9a45192016ac0444c1c14b63d040c701b21674f5ef0012fcc6ac91fa9a7886609fec7170bfb0a838e26d3bc4290856f66980aaa0a3e34fcb8cbb8003c7fffe7fffe7fff980003800018000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22854742632) (instOfNatNat (nat_lit 22854742632))) (@OfNat.ofNat Nat (nat_lit 22860151420) (instOfNatNat (nat_lit 22860151420))) (@OfNat.ofNat Nat (nat_lit 4006619830756612435845396983832095718903290080372547649777116503525438616201839648901033025920488834711439510148806000556599967202357431690561021968499486424589890613739946075903850247714459871155682165298977736107843990770815787001871131032384366511518215592159897137425308133546838916498380539213402766087952612359161392736264267872707924082822863163364167660983265992976511438483657291760355072173323607224205071414063891016783732225211909255276754726395028638495897475400306987297508828947329091829586577572955792782967628060407773550299860794464349518112700751200977491086620290423121959954011104122265540866435928279338890243378620128234936639208378956395864517006800898114702641498197639622636004749277106136836251034399297588526067459443380322679121995835260949848293655122453812028462036941961756394017689062906594032079064958914353282812053160241582095037268467414955103951966786042419780571746186368307817003275361244122824247531413747371529857840734753026110644934722376671438919031426703124159989645549827822496688031571231150026775715746753196801692484809753436613021511467862830515904908251570846639801360152241112783847401132326338124719112242906731066298598139393646301348921886785594056032667403877384898617092695688213295322800639843210604925303880902598105490837670989670767262094636938643895627038390150745371376640825826842766980614190678405192736048501488711985380499242500565800828059372337532973327789982335332707735849714784857125266559765959701531519966964067248863461275323719965916082395355808734355212101289301136260053834379121078365697302049787447516667803344625092205626410993828671871998338787642167784069509796359658201469377591045039205709009841192588569710648526004703748255491771959041535762049083426739481773876359038299906689809059363666297571147229465371393373685197875779844841469243276223383980938570751596816639093169709442218184856055159298458441401879286040643591743570760152999259519584297596397237523664701590421253157552350968086533751118781255204332794433007923778340223692006387771984556601402512754382186592406651322570549805304959501608403154728627326683416987014624557899545249918338406535491638457183178314683667967770527306569718393634221270110597714266641639590723708471529566035748389514980588827194259366178366466201057461674272127658589137654875216860550859001914972818467449498581167446419934426288443606854635073922932463256434101485239727469771587871280594934609653720390556894569682919747699882744338724734198453287691577358185628607959090911714980658703312692669053088434396749352533554177108044219572217969626542717658519678174916674148035837273447299885054135127946866005810459193678130885932436975911326124627461692571224448190210633238622351838699721148827110983713267546930392095027069149142305772567549579660184661619807283399301176883939249046377258817525041136457919213318181750016517911116886716076647790225867098188365231477788080663957010518939178805086354517004858806613678017323191448827982288557435453111327977071450109265104264027407699591137745811180077071592378641607290281639953784765801130255543839590754389008030502043888330586779708124391818717686423289558689578492835603019609688060198578105030730181300841694690746953447787849949256766732638481030684108647285632077042656325327922317466958971685252290373019306817046560797285499799918142992273773553795443399743729425662644091702541183656477614680795616420987138439486058196927710540233537285989865345957865933277643920753789210724385589252980378577138480982705672679962705925) (instOfNatNat (nat_lit 4006619830756612435845396983832095718903290080372547649777116503525438616201839648901033025920488834711439510148806000556599967202357431690561021968499486424589890613739946075903850247714459871155682165298977736107843990770815787001871131032384366511518215592159897137425308133546838916498380539213402766087952612359161392736264267872707924082822863163364167660983265992976511438483657291760355072173323607224205071414063891016783732225211909255276754726395028638495897475400306987297508828947329091829586577572955792782967628060407773550299860794464349518112700751200977491086620290423121959954011104122265540866435928279338890243378620128234936639208378956395864517006800898114702641498197639622636004749277106136836251034399297588526067459443380322679121995835260949848293655122453812028462036941961756394017689062906594032079064958914353282812053160241582095037268467414955103951966786042419780571746186368307817003275361244122824247531413747371529857840734753026110644934722376671438919031426703124159989645549827822496688031571231150026775715746753196801692484809753436613021511467862830515904908251570846639801360152241112783847401132326338124719112242906731066298598139393646301348921886785594056032667403877384898617092695688213295322800639843210604925303880902598105490837670989670767262094636938643895627038390150745371376640825826842766980614190678405192736048501488711985380499242500565800828059372337532973327789982335332707735849714784857125266559765959701531519966964067248863461275323719965916082395355808734355212101289301136260053834379121078365697302049787447516667803344625092205626410993828671871998338787642167784069509796359658201469377591045039205709009841192588569710648526004703748255491771959041535762049083426739481773876359038299906689809059363666297571147229465371393373685197875779844841469243276223383980938570751596816639093169709442218184856055159298458441401879286040643591743570760152999259519584297596397237523664701590421253157552350968086533751118781255204332794433007923778340223692006387771984556601402512754382186592406651322570549805304959501608403154728627326683416987014624557899545249918338406535491638457183178314683667967770527306569718393634221270110597714266641639590723708471529566035748389514980588827194259366178366466201057461674272127658589137654875216860550859001914972818467449498581167446419934426288443606854635073922932463256434101485239727469771587871280594934609653720390556894569682919747699882744338724734198453287691577358185628607959090911714980658703312692669053088434396749352533554177108044219572217969626542717658519678174916674148035837273447299885054135127946866005810459193678130885932436975911326124627461692571224448190210633238622351838699721148827110983713267546930392095027069149142305772567549579660184661619807283399301176883939249046377258817525041136457919213318181750016517911116886716076647790225867098188365231477788080663957010518939178805086354517004858806613678017323191448827982288557435453111327977071450109265104264027407699591137745811180077071592378641607290281639953784765801130255543839590754389008030502043888330586779708124391818717686423289558689578492835603019609688060198578105030730181300841694690746953447787849949256766732638481030684108647285632077042656325327922317466958971685252290373019306817046560797285499799918142992273773553795443399743729425662644091702541183656477614680795616420987138439486058196927710540233537285989865345957865933277643920753789210724385589252980378577138480982705672679962705925)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece507_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece507_q852_oai
