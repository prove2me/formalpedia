-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece246_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:30.179753+00:00
-- url     : https://prove2.me/submissions/0d2792a9-41de-497e-b51f-2c0e1f9e7ae3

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
private theorem piece246_q852_oai : Chunk 7568572608 7569175432 :=
  certify 0x24432b5e529e3a9127812c08defdf24c4d8a10b2ae48022b3cf428119356ec0f5e2ce855df9a5f02e28098b8540fe6b6090c7c500e3438dc3ba871d675149a0110a9fd09f6c850256342f54037686f613dc8af6dedab876b6773462c58cb240d7e9e3effddb345d7e034fca0253f612766443010d43908a7959f65d8073a467d26275c86d9ae33c0ffbe3e4d8af77f9f586008318f79f0d87c940434cf03a0a11cc705e976c805ad13ff35bac08fc036ebde826df62454c06bb8ae0049e392059cd08b6eb2a195df039a16719d969a01f39a8c30514451fff32022b740f23915455c5cffb75f91f5fe4faff6119c457187540a47f7aea59eb5871b745e8f83ad761f93b52c088e70fcf4f3d7359e803b98c450328885991bebcb5c0e7b5c575a45e89a72402c67606852c2dc111c0cef010bd0d4d569e3e8afc07fb3df3bc7007e2547373ba9f665f801bb9f0ba731c3ef312da5100f00a4920adb9996c238ee1e9fc6d1b74bd2cd03433f506717155f000a2ffffeef41de167edd2542ad04d025b0fb1b1de5c06c5c569a072b695381a013327fea4b006676606cb675243a58e580e7a6a518e5c0e0255cb2c08aa03b36dd268120248e00958645cd4bbea842a52407e14a9b761132bd773c66802a202dfe3bc443c0b0c04aad3740e614f48da081655afa5a1a31ba624049031e4ba6028ebaf6fadf92060edc105063f80924924b02dae1fdbe389cab26b7258110cb40f1f5932faee51c04c17b01bb3366d793a2811095423fce6dcb34ddb2c02343bedea4f68aef7e031b2f401ac8dba9b7a4701f8a5800197b43654ab9202407d145a634355cbf7240bbe480ac393c847ec2281029b0b989a7b6555514901e5f5f7ee2a8e3d7dbde5818bbb2e6a366794aefec90379a8f055668f12807a38052d6480f6923344b311c05319b2d0b8420ffb818e041d5df7e1ec6ad223ec7021adbecc8fcca9d72c8a0357fd8eefec71de78e524094bdcc034e0ab5b756e48115519605619077f6fc5021bc3fdcbb2c2330f0a920642143701c0c31722914081e711d8151458a54fe4814c56e106ffc72eb190c07a20813435caf3cda22818004bbc26a43652b9d1c086c8eaba7cfc6b895e8e02c90b49cdd97be07cec703894e3f11cb11704fa8a048db90089e90ced8e114023015e4da1d6607bf86067340156a3c7fc2694301f57a39d3fda09b87218067036e4f115fbecec0c26f6bd7b4e03c4e6a2813928eeb7c59c3310fc00a566778f5b14bd1e86069d7169d74984f0024301f0d58317b247d34e2181af45ed604aaab26730c036c321c7aaf0748820803445dd4bf90bd59fd0c077a3d5225641fcd7601636af1a6880483bbc301ef478f838b4b7f28a180d6aeddb8fbe33c3902496bc105de40b0fb82029f700615772d64fbf00f24d82af0db9c96921802fb79df4e245ecc0a8ce47e55c4f2ed0e080e183e41041412840f0c07459d9b069d8a7e82860350f98e330c2a7cb24301e43df9b8b3d921146180673c9573ae54183bc101f5145f6e37db3c81f80ea771b5f98fc72ab410294c4e6dd714ceee7a06fe888df08fc5d62f404666ae03374c0314ea280e796a437811c72514100d80ae15a164490bc3c25809aa12bbe453b063901641251ed6673af5d804e67ff161ace9da2fc0800c18004c8000580002800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7568572608) (instOfNatNat (nat_lit 7568572608))) (@OfNat.ofNat Nat (nat_lit 7569175432) (instOfNatNat (nat_lit 7569175432))) (@OfNat.ofNat Nat (nat_lit 78859583085708563192522032129130389505795517042463128708304082227154927190458329048697759166603048300921289782031563784299750624467608683152703279951017975584339405902999731370358749481124444253204950115823617098099635146436249211732190964675348072003670086830651839062371318771495342824701046697638970615868611936471040740620518114010542173260140292602765176556807633884942345274679037129116571402277788710712600663196541409119873061821587280162585099523901322284552460067209425794593070760349078401573757519580625939229769419904014813714397041003103181034271852709795981778679219496694177294166143457524059708310775812894671311725972234592820910011873961958032013741729738549394874607313774784323251597549958097349527117076216534100489600363087390332720603912309644897765312607894151135234810559325814162993777987779260021499835081395323245874291234846492532285026602749837073644450486697682617911556846111966090408149399218698733924538016066811576495758143750533884601352870586242720488803318367747155566364444305689064728890576071482586287796052137358363700310341561226837810417295902470056752461534447095486761894309340562470711019101240484340036224887306421925831551075392193044538361543428783406664491905515618714951478711684215444171216491844015906656723164214359077553208731695839385254925994265051730813474526611664732371146482400885881059070156452333545327825088722296518087787718713587706172404760630944958178138265226115533915187635247773949614222015732896229940872811047738664675898732799901952333232548426123681563155280501682256024384793574860824054050104954693918177150882521429589792601505362748878193026105983038590223649973463826980899835379020276946270387442944011663228203365436225233814005237636086443626348704782400099672012719557828885966138707390986280284783366991934196859990600653879901367314123917256026152365248276592229373725126103537429902512081314711487787981117738819906418005005239470065559155287418337728705148407836354072251719530327774599566340775366686288753905001244427669947664932001679407692574414014367811168036486317006035719153822710717165832061409030408304041637896618002716573015916284996564483179674538752708113801822817231994378208959008593287231292359234603161412362620712967897120321984810035235812617217836638920279491436768075845594214597160357818616443237742855234642553876259685738424222325852362230834878369973864463270774527498571689989541652062478448649383576628561431036596030938652710493407022679804909355229324769476274580824631726298573532901755920615785141493168519607625925633794624253976868235869849282946339501466779520713160419951957281815730239464657916374567050787176868347390028786010300178371627713143699218140815076569126074745860616970384913620445064301895721758944327885596284171046482044384120339377817261300839259852403473061434912223709249772127171583968655561790408119676473723156690651551441097353352263979351944995882074112001) (instOfNatNat (nat_lit 78859583085708563192522032129130389505795517042463128708304082227154927190458329048697759166603048300921289782031563784299750624467608683152703279951017975584339405902999731370358749481124444253204950115823617098099635146436249211732190964675348072003670086830651839062371318771495342824701046697638970615868611936471040740620518114010542173260140292602765176556807633884942345274679037129116571402277788710712600663196541409119873061821587280162585099523901322284552460067209425794593070760349078401573757519580625939229769419904014813714397041003103181034271852709795981778679219496694177294166143457524059708310775812894671311725972234592820910011873961958032013741729738549394874607313774784323251597549958097349527117076216534100489600363087390332720603912309644897765312607894151135234810559325814162993777987779260021499835081395323245874291234846492532285026602749837073644450486697682617911556846111966090408149399218698733924538016066811576495758143750533884601352870586242720488803318367747155566364444305689064728890576071482586287796052137358363700310341561226837810417295902470056752461534447095486761894309340562470711019101240484340036224887306421925831551075392193044538361543428783406664491905515618714951478711684215444171216491844015906656723164214359077553208731695839385254925994265051730813474526611664732371146482400885881059070156452333545327825088722296518087787718713587706172404760630944958178138265226115533915187635247773949614222015732896229940872811047738664675898732799901952333232548426123681563155280501682256024384793574860824054050104954693918177150882521429589792601505362748878193026105983038590223649973463826980899835379020276946270387442944011663228203365436225233814005237636086443626348704782400099672012719557828885966138707390986280284783366991934196859990600653879901367314123917256026152365248276592229373725126103537429902512081314711487787981117738819906418005005239470065559155287418337728705148407836354072251719530327774599566340775366686288753905001244427669947664932001679407692574414014367811168036486317006035719153822710717165832061409030408304041637896618002716573015916284996564483179674538752708113801822817231994378208959008593287231292359234603161412362620712967897120321984810035235812617217836638920279491436768075845594214597160357818616443237742855234642553876259685738424222325852362230834878369973864463270774527498571689989541652062478448649383576628561431036596030938652710493407022679804909355229324769476274580824631726298573532901755920615785141493168519607625925633794624253976868235869849282946339501466779520713160419951957281815730239464657916374567050787176868347390028786010300178371627713143699218140815076569126074745860616970384913620445064301895721758944327885596284171046482044384120339377817261300839259852403473061434912223709249772127171583968655561790408119676473723156690651551441097353352263979351944995882074112001)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece246_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece246_q852_oai
