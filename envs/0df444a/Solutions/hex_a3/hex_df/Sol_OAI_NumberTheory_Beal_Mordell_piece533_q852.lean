-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece533_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:55.208624+00:00
-- url     : https://prove2.me/submissions/871cf3ec-b387-44c7-ad20-3c46f4febc26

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
private theorem piece533_q852_oai : Chunk 23185375244 23192634560 :=
  certify 0x1ae4bfdadfb962582e860230ff3da5842e61501140668fa6e4748988720a2803f15afe17445805c44500a68ba86b537f836eb238059ded662d4adef4ce31c0d5cca38fd12243116b8e03790ee311cf19e371c3018857820039635b370e380b0d9c56eda78e40490c0306353e5670a148e9e28002553052603ee7de54501429a45ffd5eee32208a040019c000f7dd5a059c831e4755cfcb0075764bd62f61dae0869202b3e36ae0efcf675a3b2402d17a6d07168c14de813fc69fd25dc4a49c5b1c09d1dfff3788492d36080555085c1587ce3d4531c034bc17569e32c5aa20811fe49eb8feb7f377345032ba520f5448a7694b23804df23176d786f5f830c03e43705aa31d1b9cb98e040027c000e1edc52bc8e9cc3e85084b00a9216735d9c33fa2dea5805a66c7382b000556f552c077081b1666493e8678606b1fc4a045a054059e32406cbb73498698ce617e07b18c659b846645fbf32404dec7c063a8be3860e8e01c03ef8b7e9e1aa9faa4b01b34451cc629c3fb51a380016e01f5b5e1eade4100a1676991d7ba746de1818fddd07756a4427314503cc5fa5eb6d52d4b0323810d6904c7944605534f1c02409a13ef473d712068e012d19d29d376331155c70348c1bd99ef1c789d80da6496bbff74c568ec50278ff2439f1a79e3b218048c8785fa6290f92dd1c05e633a87361dd556c228012a17c7f4e9ccd5f94501712980478eb3907fe18061594848e306cf8b645001bddc03bbfa84cd158a0709d5b9a97a539aaac303c43567ea9714d25382025e334547ecd632f3c3033dfc5867a19ed771f803d39a1f101e5add3f0c069a0122a3057cec0da280c33022f9f316627410c03dbc84cac5647ec2e8602f0ca25f51512b83b002897dac69683109a82040028c000d3b09cc119d826f52d89d3406b52ca73ca0f8c448419600f147a5117a44353d5140c02bc50157b7e6027e02b0bbc167785125397b2403afb402ee352c52de18e075df52947cbcdc226d14094ef4755ce3a4395e081c56cf52383cb57927c50301023b49386c164938a068cd1bb8601a2d9789c700e093a9c328460b592180e6e89f68e34eb9ff1c50196723180e96ef39ae180b01da04e19b43f43d0387606c590383031b2180694770dcf00e0387c100564c7c828858c255f81eda347a84e05760cc1020014600060f52a0e85fbd4f6fcdac9a03daec4255b14d95f0d34b003b89af1407108a828fe581e2a2cda630062848b91c038bcf499ac1c28762fe9602d26ce32bd70ebbdf11406e3ecc4fbdd6b7b3fa281f0c415250043f08ef0c07e3338f9ffd8466064a4f4643c085e7767124043b626b85c73b29042e4802bc573d60a2d2a490b1c08c94da691b1eb236658e0459e477e5f5dbf7d59140c7594b4f141f8eb5f8605b026213cf19698b3f008371aeadeb927b54223805d8bbcdf2803c3f4fc01af96a3eb8e4d6c012280e233cb27caeac43b70c03278b763431ec91aee280607babfa0de61e1d9c50081780cbf3f216cda820585e2477ee919aa370407f87b22c99e4b89c80b673e3f5b09e7f5641035f6c09b4256325c1f805a3ac5dbd807b439410354623712da32811d81cebe17b6c966f5d3d007686f652de615572013c6bcf76e518330390d13fedbc1603c1f80891d5e149834d24bc100c48c0a5e48324822f5c9a07900704e875578616e92403c817cde13598c05e81872ffed35c82f0078934d00766a7822490ed4e81db9a065b2b256bfe301783f014a6f26cc7af059d8da2580613489eeea260cc08005180017800128000c80005800038000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23185375244) (instOfNatNat (nat_lit 23185375244))) (@OfNat.ofNat Nat (nat_lit 23192634560) (instOfNatNat (nat_lit 23192634560))) (@OfNat.ofNat Nat (nat_lit 4694219291763622975512200956290602618318776358863428921349586952124919918012936747241478678417095600224341261069253138436796189195705838710725551257259759641425417473114268361683741496744800920047113552039766860338992862164737348174642929420489154841247967136408382521831008800227613610821901318458513295088046996071046128953804502655510303848784039482333625974041419403133981018783102333449172694952107997719588045468101851295377565744215440437121230037028375972080488625367343957389926147943525395473413398687312448111537835414783552328727503601310353999008610731231716759294320523730242111159198651695075504678384790043244561789064921609242745125549074741456621696244015789846514850097468338270443817491040554654316145937007710122685248864212130802085452594290237622673746051195975816913882849765433124292850611643716380236972555433099562062278817994646882438715436081680163278064375032970555980472304927004285714961146645460978366134838458970767342491482497805900462840971858279325985698142679139030581090507947542033266833050742627546299917744807311308556719314627962180119244483835041101009996104196519186254783872617195231455794034580845168751862344174049991916428793037346903554916975635719783244357255096516436869111413148884211283878506356373625689295382953250229747839304797393776732404496171137862213132881706704720066187210372834790314481601663720361871520385531552077963271836957927323627391692503605322984248754006631016443094296922224669030859118239848417135943277406138409480586156035933383235484227166368169239036080432838707715514420459914365869866967337317421559484228763358919882499438203699631426252941380281899741811143812542824742519865669680362221261893912273659901518082711986324608043756165895885657004065471901767225082398440356638301971463257174791555067711361037106738629933640741575072976503328478267312452220203269967933422129257589267199688039089933818650611971258169154775046769824609129717495407682569299997561408692494783244163827309034010463177678536919914047998867562647649397221362002142358115672075947438656335941868089445177404702388944529001668202440049792719509931300202588092872945753964482605505491777411133458976239294535584925059943937001208377140962622028799940989484738365288209726400204968195190636144976568232583319959678822156586189429194067788392694358553838731871939977940619674241224590264894215620130561350101905590417739504074623637528399410822188675744933002370223190338488294220869579214874639522903495367927212641376434805237697652770585105207414314092730522927137870069568104292229234108683141645787092249400623685916808792917945650499880923151970761799631883341284336814357518042055507131079218420290763388329787893926175964300076553091501116532786810709703571711283617967693022668942202149982482881713375486466641129877770952263396269711588232181077005870267151920301080618438098058167278859227709781433525928138312917537331970782229648547065411254217291929648874019905072294423894428220024718969660686722065452596440427743346824302360244478937359710062881668924507870362362451948013530974651314220885067154223684697655310499283139057421382715965445) (instOfNatNat (nat_lit 4694219291763622975512200956290602618318776358863428921349586952124919918012936747241478678417095600224341261069253138436796189195705838710725551257259759641425417473114268361683741496744800920047113552039766860338992862164737348174642929420489154841247967136408382521831008800227613610821901318458513295088046996071046128953804502655510303848784039482333625974041419403133981018783102333449172694952107997719588045468101851295377565744215440437121230037028375972080488625367343957389926147943525395473413398687312448111537835414783552328727503601310353999008610731231716759294320523730242111159198651695075504678384790043244561789064921609242745125549074741456621696244015789846514850097468338270443817491040554654316145937007710122685248864212130802085452594290237622673746051195975816913882849765433124292850611643716380236972555433099562062278817994646882438715436081680163278064375032970555980472304927004285714961146645460978366134838458970767342491482497805900462840971858279325985698142679139030581090507947542033266833050742627546299917744807311308556719314627962180119244483835041101009996104196519186254783872617195231455794034580845168751862344174049991916428793037346903554916975635719783244357255096516436869111413148884211283878506356373625689295382953250229747839304797393776732404496171137862213132881706704720066187210372834790314481601663720361871520385531552077963271836957927323627391692503605322984248754006631016443094296922224669030859118239848417135943277406138409480586156035933383235484227166368169239036080432838707715514420459914365869866967337317421559484228763358919882499438203699631426252941380281899741811143812542824742519865669680362221261893912273659901518082711986324608043756165895885657004065471901767225082398440356638301971463257174791555067711361037106738629933640741575072976503328478267312452220203269967933422129257589267199688039089933818650611971258169154775046769824609129717495407682569299997561408692494783244163827309034010463177678536919914047998867562647649397221362002142358115672075947438656335941868089445177404702388944529001668202440049792719509931300202588092872945753964482605505491777411133458976239294535584925059943937001208377140962622028799940989484738365288209726400204968195190636144976568232583319959678822156586189429194067788392694358553838731871939977940619674241224590264894215620130561350101905590417739504074623637528399410822188675744933002370223190338488294220869579214874639522903495367927212641376434805237697652770585105207414314092730522927137870069568104292229234108683141645787092249400623685916808792917945650499880923151970761799631883341284336814357518042055507131079218420290763388329787893926175964300076553091501116532786810709703571711283617967693022668942202149982482881713375486466641129877770952263396269711588232181077005870267151920301080618438098058167278859227709781433525928138312917537331970782229648547065411254217291929648874019905072294423894428220024718969660686722065452596440427743346824302360244478937359710062881668924507870362362451948013530974651314220885067154223684697655310499283139057421382715965445)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece533_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece533_q852_oai
