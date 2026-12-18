-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece383_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:42.350122+00:00
-- url     : https://prove2.me/submissions/f5c1c7f4-8b3e-40a3-b644-fcf4f8b35304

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
private theorem piece383_q852_oai : Chunk 15066829332 15068046036 :=
  certify 0x61f3a46966847f29236380a5b6ce16394c336af91c028bf10f61b5bbd12f28e05cf5d980bfdfe3e723c701d782a98b025958888204da86b3d392c2959db14066be1f29bd3572b7aa8e061fb148a756bcda319140c60f2a0cb98153651e2811ad4e35ff4d23e9ef0c024ecda8064f269df02281b0e62c4048fbecbdbc500c5644d0888a2f5dd68a01f89523fd8bb7552631402507eabd928c98006081439ca046a8db8813d0284b7d9af14307ea88204820432e7bd7549ef040db7540096988ddb4686032ce8364639a9ae1b0408afcb425cc7aec7b2081e0265ad52a18d8e1410167aaeaff925a9f11e1819c5cb9bb260f8eb902d4e862bba9c851ce820292ba4f78678942e408d4ef5cd9ca431ec7e0117ec4d9ff2e58b703f737db54fcf6ce9d817e084c5fdbf9833bd01268a465ee0fa95e1f818779d477992fde20adb2c0254c9bf9a1af09a81b128850d514c6a63f8c900d8dcc18f33ae11d7a022dd299bfe3d2f78f4011902a0f3855f207d76480a0fe29dfa111272ec0375851d347c1026e01f075c9fd5470fa20b140c737a2082361681c80747006356251c15bd016723b1639bd58ff0a18044f390ea92bd7b5020fc61f6960cd5723f2380703cb2c469dc01017a9bb096c0ab96f8fc80b8cd1c7e40cffd0c489a8099b3d2d5d900341eee4bd298edb7ef629912ae6b1c7f8b450257b0c6e5e85fd9b8062480e98e42ac06ba7585ad8285a962081c7b2264e08004632e9f2c030d36a8e4bbc168b51c83e6c8186e02e6c88b2bbf3b72fe78f64a29fc328e018ad4331d317fb635b149d5409a878fb3579fd9a7d880f2eaf183047f766f2c0d2d7bb3ec8357eea6080fce2ae6a68c013ba245009138fe473bc7b65e59d3caa06f954137367258d3b3cb61dc6f83bf223c58e03c70e21fc46fa4aaf401885f32d20f3d31f129936a8047525f6c328ab0f4856240824b45b2afaa380985031be2ca0adf4261c11ff0d3e72a51d31dc303802bce34f7ddeadd805988009e9abd0285b415b4c042bdeba815735dc77f76867567cb43b2114029d4908c497b438a63d09e03f85a4f25b1e0c37fa09312751b0fda81f412624ea361fb5030c60d04ab5e4b50320a5819244e09c8c5e659ad0c038cb35a54ec0e05655aa6807f987259c1acbb56f71883e9dc2e64dd3e4807dcfa87cc2789c5bd0094b1be37b7747e4d05e58156dd7e494e5acdb51543546b20636748201f2ca65e9a5d4d776a16549640e2a610f36e2b91a7a1136558176aebce47c500b3d1e5d82867bb17a01f52e0b0a3a7fc1707aacf02d171993272d5667988346bdc3bc63ec8d2c0cce5e28491c2857d028e074143f2f3048a4dcf4021b5f3dc58b75c807fd4a8819ab0c9cdb596f34e0eef9fe5d0a81374bc329a004f145ba924a323ca4b383855a889de0804616a6f30fb6836fed97d5d903a41e64c698e70db7c24d69f8837ada82bd9c900c270f2b2bfd55c3d57f45b55d1958c6449008bd9475c167ccc61f8051d3aa090b5c9b46ba9c5102d205e8f04763e1b7851d3aa090b5c9b46ba9c5101b47657212a3861986357898cbd7446734470327167fe1a135791cf394c3894c31acf32c058f0263da87ece5c80a0c09e444ff3b77605a72a0c0f5815a7f3d59dfd71862444dd98e9d24033014e6a97a5504da08053003b5a31506583167f510302d03e210c6261a87ff646769681a29df1d3403a27d4e72f6558ecf8209d4f26f986d6f2409826dcc1ece6904d7e009ae37232d35c4855f186f540dd0b4ca5971158746f9c426353d534a698c901c4fb6fae253646abf2aa09fb20dd9b0c0c8c74a8f94527bb0098c7eab144770824f007b0b1549118d1c7d21800fd66c4f12a0a3500d83df715079bf680d66ecaa0596f37c41018b3618663efa69cb8a8cf22818bf2bc5e1b62cb4eec137dccecceacdbef572b800af8b6bae554d18ebef47c92c35096911bc33dd15f444625b440cec81c8c723c9ee61d8e01c82db1bcf950c7ab0403998270b8e94b55a2d863c7b601c98bba5ac457b2f0c0a5386084cda663956e78184585d415617b0c83587721d273c0d75f803036c32dca49c9bf344e547ad7814023bb567a28004e7ffff8006180046800027ffff800017ffff8000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15066829332) (instOfNatNat (nat_lit 15066829332))) (@OfNat.ofNat Nat (nat_lit 15068046036) (instOfNatNat (nat_lit 15068046036))) (@OfNat.ofNat Nat (nat_lit 1408378007914345990090018659871908111730335648035026654657198427672727151050289528799568286166418686294285469997836936939054491483974164248591986167868146710676986818656315355775890748736871475771194989873039722585593954056755871197421279143041940024359445167893332472699710936294128337229400319075282628696069804047046310344689768642901607418958538733086042067281286656419234820845727323897543249624294606375244934926782539966814312278798970690165727434090980341745374146536775868889206051252051935246921067500289067465338366792286810737130254097170901036881202830445415884647887460724263789789126681130016292103887603878443444934665399309169154826266692249391398840876589467325582496824056452872526002131360130113953306480933849220406976011335851098622677510218728870132795652079701971990497303725087487653977249809050390534114103664602017840034118288579870649314299952329285943352350710178896357249786499561769559705961601961667685307465374652370607741232761712759783264701822627870239305792316942840296629346651470573744142235706485568076714369997151232332209115659683601737940384900113021531672858947666125220216781579332539539945715304643108641329267261257449310573067660557320871650518987670717945999602296771406868193808684791973209103887044215164633763949141294461313074237715131996639887440298068187374357302663187718962883449931187121749211715443846861767038935558148630243684327246074618161532195305616345892849968359032108879397863785805174804295899040151063118654064398173248320856970624694096371069887166886564876497254608012208904310498166209489362828468964079482112590318135663987440012481033242138609247599326754620149062272477973836315836570609582327087314008195751257453136567629149369524198158564239479326085174841416797776983927462668151049633202764580666149612200608521868991347505386577371287536880433661617624467161416215340191812996952011613877611450265103190903450367890631152150314179624459842179838119500757883714242076680323070333049010617997822562435776904485295082884840010714553089315880408099870006687441520756560830919987538347091694652692579024467746819967177872169386944161288207340958791233123844331459091368871971587110844076979277364769379104833366466221581587465772011078803095693282920671402775363039236524086804552408457396976112247938752463195323851466908313163686364813507388801657495665887910466029492517941455906302949662502071978025132871453667839351693565447860816513269485643596060402324730049109391109670201344506146298740604032749572275090601201871462900754845750236754899151928168606070484999200680543755823421508645463863874790669246001219816393758567180487307412141081232765456320448869272365430723893947834662770458865012011093049346343146527285517459927311867884523848046142618903608095137380649370443060256023065411879822481687557883701679890244038875052701731820886602581854572011110453267899536518748370609416395165560296090149726639853995375847172763872791218945631106505775852555258939132422819885089742759508800829016736898103840249941719998174351151795224094510229932952220717953505038751044725014552348372818795220779494528881119689743161514473757308710215545849101752120963540875545393259154438832359878887551466709487445861176758465480719436271683423967910673848253232979318570788432746611570569194563267256601865536109824341805218597475926823281399758853886932648796981884388908289159167910414487143396631949302809987521029538011202732112537433920303784727726723774636637086813657661124002022521119558860298800284096133415100804416830065094767729036028569792620086675038834317305409465281770523102903011130515958652365866564025684369054120574909178309372548326863711449395476105573498426314187882274226179) (instOfNatNat (nat_lit 1408378007914345990090018659871908111730335648035026654657198427672727151050289528799568286166418686294285469997836936939054491483974164248591986167868146710676986818656315355775890748736871475771194989873039722585593954056755871197421279143041940024359445167893332472699710936294128337229400319075282628696069804047046310344689768642901607418958538733086042067281286656419234820845727323897543249624294606375244934926782539966814312278798970690165727434090980341745374146536775868889206051252051935246921067500289067465338366792286810737130254097170901036881202830445415884647887460724263789789126681130016292103887603878443444934665399309169154826266692249391398840876589467325582496824056452872526002131360130113953306480933849220406976011335851098622677510218728870132795652079701971990497303725087487653977249809050390534114103664602017840034118288579870649314299952329285943352350710178896357249786499561769559705961601961667685307465374652370607741232761712759783264701822627870239305792316942840296629346651470573744142235706485568076714369997151232332209115659683601737940384900113021531672858947666125220216781579332539539945715304643108641329267261257449310573067660557320871650518987670717945999602296771406868193808684791973209103887044215164633763949141294461313074237715131996639887440298068187374357302663187718962883449931187121749211715443846861767038935558148630243684327246074618161532195305616345892849968359032108879397863785805174804295899040151063118654064398173248320856970624694096371069887166886564876497254608012208904310498166209489362828468964079482112590318135663987440012481033242138609247599326754620149062272477973836315836570609582327087314008195751257453136567629149369524198158564239479326085174841416797776983927462668151049633202764580666149612200608521868991347505386577371287536880433661617624467161416215340191812996952011613877611450265103190903450367890631152150314179624459842179838119500757883714242076680323070333049010617997822562435776904485295082884840010714553089315880408099870006687441520756560830919987538347091694652692579024467746819967177872169386944161288207340958791233123844331459091368871971587110844076979277364769379104833366466221581587465772011078803095693282920671402775363039236524086804552408457396976112247938752463195323851466908313163686364813507388801657495665887910466029492517941455906302949662502071978025132871453667839351693565447860816513269485643596060402324730049109391109670201344506146298740604032749572275090601201871462900754845750236754899151928168606070484999200680543755823421508645463863874790669246001219816393758567180487307412141081232765456320448869272365430723893947834662770458865012011093049346343146527285517459927311867884523848046142618903608095137380649370443060256023065411879822481687557883701679890244038875052701731820886602581854572011110453267899536518748370609416395165560296090149726639853995375847172763872791218945631106505775852555258939132422819885089742759508800829016736898103840249941719998174351151795224094510229932952220717953505038751044725014552348372818795220779494528881119689743161514473757308710215545849101752120963540875545393259154438832359878887551466709487445861176758465480719436271683423967910673848253232979318570788432746611570569194563267256601865536109824341805218597475926823281399758853886932648796981884388908289159167910414487143396631949302809987521029538011202732112537433920303784727726723774636637086813657661124002022521119558860298800284096133415100804416830065094767729036028569792620086675038834317305409465281770523102903011130515958652365866564025684369054120574909178309372548326863711449395476105573498426314187882274226179)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece383_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece383_q852_oai
