-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece631_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:04.01942+00:00
-- url     : https://prove2.me/submissions/0428063c-bdc2-49ff-ad35-cf4bf5003c01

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
private theorem piece631_q852_oai : Chunk 34131763272 34156196089 :=
  certify 0x6c7db85f164b163db8e3802ab5544852a47fdfec5006ee87dcfc226be3669e581e4dfaaf4339a8aacbe4900bbf86fc915e74ce6b392010c22a4ba8090c407991016a5cd43cb60a64801968fdab7d817d81684900db56b5ff5247054988a581362bd517f253d5f7b91c021d5e8b588158132f924805948c6885c8c7b5d24502c0ac6e0e6e18c379f810003f00013156c12b536d1af514c72c00c27071150518a7bf88e02aec61b61e1e03183a124029deb247b55715e2f48e019db8b76b287b9f2dfc700c4f36b4a47a1fd358200f5e516115eaf80043724080025800095d0988f16c57f6a3c8604609303718c49a100914081980e16ba08420532280851d37efdeaa2f30ca490040725b6314cfc8fb43258049b28179b76e4b9e50c03ceb0eaeb86874b0038e0236d1321dc987c17d4470059366a45227ae480eb920134bb7fb4cf447fdda4700a76d6abdced40fe74e38003402ed85d87538eec5004b223ae5d8232fcdd8a079621d15d38d8284011409739b7d175f0c3a2f62816a57e06aca4083a590c080028800083455c5803cf3a55c56396032c47f6dfd2a9e70f40e7fbcc28d3507548218e0692ebeb362c62cdd20c703f60d31d9fd80436521805bd9639bdbfcc8eec0981dcb9713659c904e281b0a46d1d07ec584ec08002a8000723ae9f8089990d07e0a4812891397a0cce1354eb12c050602c83792fee596a259a92408a0de4bfbd4b512cd48e01c8c29905ebf7ae6439cb0287d7bc834ada7fc158a05e05ae0ee78aed643f00f36da48e1474cc965e38199c8d8d190c385cc90c05d94326a6b15b517086047f2ba36d24fce3bcc3011157e54e5682daf1f81000590000e440ce8c79aed3cfcc64900c685e33499ea915c8f920666aa960b29272c325140ec4bf910f054f99f6081aaae734d1a76f6b2c1030c9ff064e3b1ce4df80cca9699db0f148f4c100854604953f4466a03c849a11ad8cece530408002d80006b3d36b09cb439126478e04eafd24c0e07aa6b8a4701c769b88e74be5b4af2920785ce13be2b8e3e21040dfc15a2d2215c77432281b6a4e5829212f183ec501129a66da2de11d95f8048a2c79a509ac170c103a9e18b8473d3632629258035b47b6de3550e26691c007764177fcef2c49d12480005e823d03ef9a3902004012de348e5947a07b2af5e721e19823b03651d285055ef8bd241a580727f9aa8a6fc7deec0c88034430d5eb05c238960231e9db3f9c1fa43b031e77c2bf9f41195358a05a578e3f8c197bb2f408002e8000525612a9a8ac5362c038e02ae23e8e3b88a6d401f4bddb25163ce0215e48193ec90ca129d1b19f0c0309a4de1bfd64163a081856f26983c7f5ff1791c034e6e7964e308b9c59ce680a27c24b0d6d13533e0b2c0032960b938941e8e7e0082e865e1823706dbf01ed77a55b24d5cb5d8064206dd7103c5337bc50099f3fc0a0a31fab5f80e59d02e4f1f2b0c0ac503f554ee7c430a5e0ece381a1fde1904fdc972ec08002e800053da81f5ee760bf654664811d4c0f43a1d1a770fc05f8f7edbccd80a2b49a4800cc1fc75e0599728e91c0ef78cb23575e08e47e0325e0304dd76fd1e4247037ff1a49ca1d134cdf818cc7a8bd8b62e0c410c03b5cfb62ee325768386028301e7ef20f849a62d7200a5d40aec832e79e90402349b2288c32fc66b7c96069fdca1055b516eaf403650b1b7cc80a8837bd96016fdf54a11812b6bb00d58cf5814961b845f806d4310ca022284f4fc037f822af5db788b3f08e06ceaf9e73f60eaa0f40dd379aa9204fbe0dae2802a380cc2b27c0adc079b6fa3d734cdc2ab22800ee9539404a32c1af86494c0c96f7e398f15071c7fd9ab1b73ab563de930c0e6bda62174cceb987e0400174000227118b6a730d3d2394300d015ff4818ea3bbff8a019c136b6eca542e7ec3007aace0b6b341ae1b08a0058e721df73d4727bf00b7877529dfa73ee2a1805056d6fcf3b2a7aec08002e8000d800108000580003800018000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34131763272) (instOfNatNat (nat_lit 34131763272))) (@OfNat.ofNat Nat (nat_lit 34156196089) (instOfNatNat (nat_lit 34156196089))) (@OfNat.ofNat Nat (nat_lit 75917907011253095776677547448252602526903028921244798596736285928952942207833672050403529591584874799765502946548847450602302913463548796071462058215513115639958256707420590244954319278125376176539969333342543748489544513034381698050149641952792104939899075077516085457096124212076933868674312487739867904081846531267010761347501279891700190442193956283572374495772171866322586531425710548392926010150584733184056991576723046239897558841757777680336695607946426265496075811232387046265303246141931566872342504140188463088486899912112219008992242549837293199651577521745140985931680884788062346983784207142258678700949200722362597368824289484619531720189542864197389221071970697407086564220306129013974603174606698761773441086434508291220948810588540228337903359517939561079279289342292191986278864788784095017627712216415839931524542346821413102786257657098577120924636368628718341704413354894204661069874078045868307429608931154425696523236808090598129557926462167320285087465398109281528352885111681744584930476483137620907487831678578142832502990568482299440343603734031889247320867769261020539493886005138380309861669732471641072101928635798661189988753299070415666842229501380503134100271747677956600959160544427953686792034060531538723141235507488322714710333387941710593433388360600534158221969445622250928563686727744514726312297239177010099849022894019611283465341489222008225884453498460676045118832435560466077048969952420332836439506335356972229225063067439655097435987405742626124925659542248398361621602902187765202649777176941281146765824548833508950835037187671460350260626752830265980526648826754691766328800602818026716744126269833336938844137354945057588569048710393274849688369482142279545169136352588600885173113345562121570400699945988597160896575918856086279808621351648238809910385800764166176679759462664912508570999247528868921101955609649763559458739011306685133497334755660227219085182892026252974142107495572751526833790729123413989110102409807745856232308553442890980467731299909224175208415130828837859785831937507437002288469148577615785672346410508937807774058555895612317357991265504360149134674123903026794289433846800687540422168993796564826960159444414082773628587755800327702007718213345270856096047138296114224079213196101958699893302460039649438212407088312170641783043318118602509159942390225917869636637961744872964068782988784527449303937673076943448862698855478604431222608203093323304157423476402538451878001501800509934520369465655626681827028487436523930121723334578430963550138482534648040851724560739319090400010891567286570049131313708306448448051908394341521851845081945535246789801535295204728136893153386701141738932580662970275909430706076008054889986366254070238872393944223837268010177786719480703379750080431280020863408199145553851804923261671010403374325299723823505145704423954951611931020621403273732892181172681514915072800282142092091593966877455927049973315120828095838894472037337246611632465732413073070370101963208397674517231856929636146688658290857691223821119322266022725551844076133885174465450379161478066256796488962992071338922962389170666618133279179040188597443541237861928554047548574234829798067704494669198671675797849574413206599597319363111771025403005032606169054513437122601273712452006723344333779451415473755245523026292955269038131768399285783913338354874637232590527668659638724710812134682853267403658864012976040743321182939954894327892054097794591294267203627732577594900488) (instOfNatNat (nat_lit 75917907011253095776677547448252602526903028921244798596736285928952942207833672050403529591584874799765502946548847450602302913463548796071462058215513115639958256707420590244954319278125376176539969333342543748489544513034381698050149641952792104939899075077516085457096124212076933868674312487739867904081846531267010761347501279891700190442193956283572374495772171866322586531425710548392926010150584733184056991576723046239897558841757777680336695607946426265496075811232387046265303246141931566872342504140188463088486899912112219008992242549837293199651577521745140985931680884788062346983784207142258678700949200722362597368824289484619531720189542864197389221071970697407086564220306129013974603174606698761773441086434508291220948810588540228337903359517939561079279289342292191986278864788784095017627712216415839931524542346821413102786257657098577120924636368628718341704413354894204661069874078045868307429608931154425696523236808090598129557926462167320285087465398109281528352885111681744584930476483137620907487831678578142832502990568482299440343603734031889247320867769261020539493886005138380309861669732471641072101928635798661189988753299070415666842229501380503134100271747677956600959160544427953686792034060531538723141235507488322714710333387941710593433388360600534158221969445622250928563686727744514726312297239177010099849022894019611283465341489222008225884453498460676045118832435560466077048969952420332836439506335356972229225063067439655097435987405742626124925659542248398361621602902187765202649777176941281146765824548833508950835037187671460350260626752830265980526648826754691766328800602818026716744126269833336938844137354945057588569048710393274849688369482142279545169136352588600885173113345562121570400699945988597160896575918856086279808621351648238809910385800764166176679759462664912508570999247528868921101955609649763559458739011306685133497334755660227219085182892026252974142107495572751526833790729123413989110102409807745856232308553442890980467731299909224175208415130828837859785831937507437002288469148577615785672346410508937807774058555895612317357991265504360149134674123903026794289433846800687540422168993796564826960159444414082773628587755800327702007718213345270856096047138296114224079213196101958699893302460039649438212407088312170641783043318118602509159942390225917869636637961744872964068782988784527449303937673076943448862698855478604431222608203093323304157423476402538451878001501800509934520369465655626681827028487436523930121723334578430963550138482534648040851724560739319090400010891567286570049131313708306448448051908394341521851845081945535246789801535295204728136893153386701141738932580662970275909430706076008054889986366254070238872393944223837268010177786719480703379750080431280020863408199145553851804923261671010403374325299723823505145704423954951611931020621403273732892181172681514915072800282142092091593966877455927049973315120828095838894472037337246611632465732413073070370101963208397674517231856929636146688658290857691223821119322266022725551844076133885174465450379161478066256796488962992071338922962389170666618133279179040188597443541237861928554047548574234829798067704494669198671675797849574413206599597319363111771025403005032606169054513437122601273712452006723344333779451415473755245523026292955269038131768399285783913338354874637232590527668659638724710812134682853267403658864012976040743321182939954894327892054097794591294267203627732577594900488)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece631_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece631_q852_oai
