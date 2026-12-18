-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece384_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:43.360154+00:00
-- url     : https://prove2.me/submissions/f5e800a2-c9e5-4280-a0aa-559c283e1532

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
private theorem piece384_q852_oai : Chunk 15068046036 15070484532 :=
  certify 0x327ac9b60f98ff0210c4900d9e213f9531f1b9730a581decce98994decddebfc900d4107cea6d72592cb392066647ace4958ca4a5ec7025cd054dee6e6b6631638164b8cd89f8c0674f364902044ed406b5781274de9205aa0a1ac798e69370198f99382fc156914c8a0414db1e79e30af6061c7029ee4cd8dde6a47c7e1803ea6b1adbecd9ffab0c082afe92af74ae6cefe280bc4989456441c2af74500c4878021851e312221814094fa398d7bbc8641004f2c607d16e2af09f80b0abe98b7491022efc0e604a85721b13b437e06d2111fb6407df66f40e779c523f2225e56ad8e01e9d81d4467811e070408be5127e46234122498960455c27c8d8e4484c3f03a068578b2d1024a7a04f5ddc50f77600e53d724099a257934df541355e6480643a2c76f7b1d4dc042ce3fab472beb81e80068b0c9b4f40f03901ba9500627a401371b63806cf0c8d8c91f7b50054c1e2bc543f6206bda14bb523ac78d29140e10cf2b1ac15dbb0a080716617a9fd566dfedbd16fd9013f7254b4f9014f71f1fd87fe2d3b54bc646edcf02a01f166f103095b80334657d3e9d8d7a4eb720cd900121fff92b9b5369f9f0a9f14fa9d291714e14f025c72024b909a2f2fa1806b94c663e0590d00746bd55031a3a3fad3958669fe1ef764e0ac32cc6b5e4b00f53f82952ab2553c6c9201862f9e8af36ae36e9421fba23af8d7fd0e1807d13dd3dbd68677bd0256399546c99a488cf8a01e09963be24266b700ad68da4a5d1a94f7c23800c8eca42f9c4eb1bc0ca14c0bb868ee92a5d065be3809a572d98fa9407fb4f024dfa035ec980d7b9f8027304f65f4eb8b75e00d7f56c03e3fbb9a51eef969e7e199977cd2bc456849152c02cd69684b0a55c0e904ba73bf5bed1631cb02ee7be8be46105d5d80a0c043cca6bd4335956df283009fae98c0a2d59cc7ce6660fd759768ebc7031b7bf56510b02585f805f4f82f302a41eea6ccdb4c029df156362d55bf5f3e3da29469cd403bc59cd88329cca64ecccfac804acb3aaa18cbbcdba735be066c72a7154fea2681e6874738d6cd943900830091386a897f33ed98a201c4d23f28def90d3738826f2dd9b7f475b860196d9f4a269326cd49d68b540e0a5515ed08b165f1daf691b0b2cdc24dcbf340eca07471dd25dabe2cbb5acaceab7aa72c0358b5803d1179b570b8e04ee122f81f2dac40442813b848be07cb6b0f510a0165384826c8faec910a06b8132f24a92afb8c848e5c476483c849605c4dafb9fd3db728904025588506af6c95cd025c3f4b6068f7396e240fe023af8fe13ff00fc6a8cdb7b927813270baccee198cb82cf980728d91263a3dbd2880439e1c5bd622cc4f27d04268dead186c8a01530d9657a26a35cfe4a04fd1d61732ca5807094e285ea52e1d51450045673d5e48c0a76439e9a00ad5ab32308154d3d1159cf57923029d90e7a681f9e68f14861930d0ec2afd10f020fb9d803d0095b5c8a7aaed5afdf272be98d8601bcfcd1b3d671cb2f403b9ed30105c1e3a13a4eda606edfb4c5d0182c33293375c9aa132f3d77de680d98fc0d8a8ad8005c7ffff800617ffff04d53b558d1ce37a4259606c35eba297ba1e3cab94b00eef9ee04aa1bb3153c9204338cff87e74dcfc91b240c9fa5d571ee7e77f628e0249b1da323160096ef8cb021aa382e1b3a3c353d89201afff37174f025dd0ed2407006f549bb8dbe44cf8e022745ec4f3f086323040d6c3df790c4c21d266a48197952892d018229b92c900eb7c76a0a5759f5cd092061c6a7911c3d1b5d463240800618004d8000480000800017ffff8000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15068046036) (instOfNatNat (nat_lit 15068046036))) (@OfNat.ofNat Nat (nat_lit 15070484532) (instOfNatNat (nat_lit 15070484532))) (@OfNat.ofNat Nat (nat_lit 2600585624991578964348439053951014663073273856603464776910112134859074341259245357110582902135188417802345043101953351252590284283843298311873635179089427961615963981656312780586548222959225810775184258517365714898455446171883823670270785738506864919419143401361128372177156099828048693288764531410024210483780492034171649495927377026612379004883676984909640333230522733348452754191694061069691812611705482403905931620092768952432400661368694454406651697657153044774436280444189402754167671533355882533777713990129838558344976199052911807919360464211984328764049776874481348970524330781783065959508579569509721842733991459971346891770601529902540598556231603405724952857530935977957457409342433062272152515482014810394857974617332285385969009270031186183604482565681446052339751678155365806952090548230821216862379362391244952603195686057944709300538629150775093074092579451384627123811151072910167650061620757455216272985184451161515523230201653570611316039641402691202052127398105105316183827435219887062399323632369397813883308989419596899809871724394545676746027865723796776524141888571869602340241356957280730738580285108157523173669257206508580216922442867737497829167313688869437790471010904325151765388611685892186254138113686045448531232805667532561425971540241877683627942372805422457787257079724271037558063917047942662276107037167463972257763490100472230987628939891404659896090216086377873718048050367944225975850698047578024604821876895804369225596229945558459492029547715374515942224587098525412888834463100889104956961920980866682173645645442284785419178070216091517364615324311061091457080671454827532991606209472139264323875841753464013108427943208653744477224134260440630313927550303116074514992249792116898025604029106885445755754125567617222408984789663708836285507851276550563987997281195624893151016871156489746827495157588749506758630807652056030859469764965225640922747866394197470357097409037051977172034246230768243954353564656405615597453555686269445847581172931957737878737993610060005692900572668628786025831173758108617980900548200570734170705436947439683431461147614396822916850727594203891061342601879471938157055726135903369586140935231336457314967926686674792058349526108522098223529853118735449455800816353577137042315273179803366339459398255877089341045696436157405420355356897620646625314186478457477845053536415743969113550980899668579787724866389014675650910376670510758581329973139739120337585395921909198047907701551181403053072478356612135406623815582583570940062640688466110189980236013540439876246038588171096778676897929262134329371803640000287700606542888883588911015788576993489994695139299541760204753927745027877989257139474758052645076071172611756487847425696536739799229674475945809070544262583479362708045719962278482582674527866112728512415182259176462024978737312194168253095859191900406144407862538446766502647898236669703762929728610498647319274482076289852651507342525746401373241395893741979933378686079365891879420465269022876037223813134590160194743802698502325339747037607666338258579885809417597005561269818443042246624512444037167091910022449545442215736015728831627267) (instOfNatNat (nat_lit 2600585624991578964348439053951014663073273856603464776910112134859074341259245357110582902135188417802345043101953351252590284283843298311873635179089427961615963981656312780586548222959225810775184258517365714898455446171883823670270785738506864919419143401361128372177156099828048693288764531410024210483780492034171649495927377026612379004883676984909640333230522733348452754191694061069691812611705482403905931620092768952432400661368694454406651697657153044774436280444189402754167671533355882533777713990129838558344976199052911807919360464211984328764049776874481348970524330781783065959508579569509721842733991459971346891770601529902540598556231603405724952857530935977957457409342433062272152515482014810394857974617332285385969009270031186183604482565681446052339751678155365806952090548230821216862379362391244952603195686057944709300538629150775093074092579451384627123811151072910167650061620757455216272985184451161515523230201653570611316039641402691202052127398105105316183827435219887062399323632369397813883308989419596899809871724394545676746027865723796776524141888571869602340241356957280730738580285108157523173669257206508580216922442867737497829167313688869437790471010904325151765388611685892186254138113686045448531232805667532561425971540241877683627942372805422457787257079724271037558063917047942662276107037167463972257763490100472230987628939891404659896090216086377873718048050367944225975850698047578024604821876895804369225596229945558459492029547715374515942224587098525412888834463100889104956961920980866682173645645442284785419178070216091517364615324311061091457080671454827532991606209472139264323875841753464013108427943208653744477224134260440630313927550303116074514992249792116898025604029106885445755754125567617222408984789663708836285507851276550563987997281195624893151016871156489746827495157588749506758630807652056030859469764965225640922747866394197470357097409037051977172034246230768243954353564656405615597453555686269445847581172931957737878737993610060005692900572668628786025831173758108617980900548200570734170705436947439683431461147614396822916850727594203891061342601879471938157055726135903369586140935231336457314967926686674792058349526108522098223529853118735449455800816353577137042315273179803366339459398255877089341045696436157405420355356897620646625314186478457477845053536415743969113550980899668579787724866389014675650910376670510758581329973139739120337585395921909198047907701551181403053072478356612135406623815582583570940062640688466110189980236013540439876246038588171096778676897929262134329371803640000287700606542888883588911015788576993489994695139299541760204753927745027877989257139474758052645076071172611756487847425696536739799229674475945809070544262583479362708045719962278482582674527866112728512415182259176462024978737312194168253095859191900406144407862538446766502647898236669703762929728610498647319274482076289852651507342525746401373241395893741979933378686079365891879420465269022876037223813134590160194743802698502325339747037607666338258579885809417597005561269818443042246624512444037167091910022449545442215736015728831627267)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece384_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece384_q852_oai
