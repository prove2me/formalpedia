-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece469_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:41:30.658485+00:00
-- url     : https://prove2.me/submissions/a684099b-0c08-408d-a49f-fb68980bfd41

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
private theorem piece469_q852_oai : Chunk 19256576909 19262623752 :=
  certify 0x5b65f468ed061573f28a02f67f1c931e2cc10f4300f815fd02826447a98200b476968a5f7c3d13f035ad80871e74ca137a0165ac6fb35495f88c317340407924fcd385d9832081cb46fad1e0cce2d0b0c90120b6cfb089873adb645b69807e1ff9e1c7b62cb952a632e486ab8b40d9d9601e3c0da4264bc05a64300fb935063e65befdb41da781ebbc7415a912bb393fa84712d4bb6f9e62480429680a9e50903f2c10076c3e65046ec0219864bcaa06d060f61bb1f3ad3b1397c5130bee34bdf2509e076339ec85072ace000cdffff25b115c60f5e7a9b57d920357739cf961d8ed72a9240f60c70d1ea5da02afa28158d6c3a5ed5cedf8ac500e304d4e47fc5bdbdf81cc3bb3ddec63f4c3d03350ce27fc02610ea96380beabd5b51d44dc0caa32c03a98573fa82b53f34a03fbae07db9173d9ab1d32f3681207d3e255322782000d56c0fcc51b6e8bf00f2484f513a72c8daa76581ebfcae10596ab2800487fffac738314c9fd5e999812480f2465c2b1cbe58022972c0d35e779ba04a7b90918e0142fb5d62af481b1c3140c3674d0eb523c613608186f45a2d394c47cafc0eba5a3f782914d3898600fc451545dc38ac1fdc703566c66fd4b6fbd03a1804c87bf3c82ff366aa2c2795c01fd477bb614425a7d90cdf3acd7d6af851264d03ecea00fc88502fc5fe3806d851436207673fcfc0473aa8e19a32a87d204f2ea80e1b403e7fb4f0cb9228981baefade781ed2481be9b15f4f9a8cf83c0b849e189e7fa42380aec324068a0a53cdc10311fdab91e9394a79379073d6228304de489dde5673af3893913fdb9dc562803270c056c672bb2800477fff836ccb1db459a0e697e04b14824d03dcd32b517cb0000d7a6b1c19e64c2ea38125a406578d15bf75a5b2c0ceb06f1c57bc5c4bd38e06be94c361b85d4b970c7010a169e5628a231ddf80c4adc98b3ac3fa7feb1c0601f9462ebbafec9358e0206be5ebd5b41edaf402c29c6516a461793ea2819030f095cb87aae4ec50071d77a0359ecabed82023617207fa2004e23040eb2cddf9ad072e5a60804096c4963e5760d54772c0a330c2edcb12e7497e018d09aef3c388a0bb02a8e12d2f7457bf97a01ac778b80ad5af015b31429dcdaa101d81897cc052a777adb900fa794d5483700eeec7e7aeb80cef639788c21cfb8f71579a5a7d777aff16de581cef8d1638f5c5af4c10349f314d54e01c27df2381ac5d56449834a30afc045d0a6ca4e34eb3f877b2aa81b922fb95fadcecbc99fd92a76238508ab8606e618ff639cdb3ebb009bd25157ff466852e6381b8330d823eabacb53c3421ed720982f7fd626800d52207bb0374beec0d04581d44f2e2000e246a907e7aa5ee7fe9f532239207fc9b21c8842ae093d92f9c5cde2583c119a0760299a37544812e0c30386f2f092bb518db1b35986a37a29b2395fb6b5b90e21909b2bee86aac62f67816be0731028f6bb63f5fee3b93641ecaee281fb476fe96df478cec0ceee4992a069d1970e281caab7aac1563a06ec0ce7080efbd60187ef65b9cb193fbc21e573bf18179a0c19879cf7bc745d5496b6981fd709ecf4472bb8800457fff674852250e90ffef8918e035e190d33f618d6d30408004480019800007fffa80004800028000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19256576909) (instOfNatNat (nat_lit 19256576909))) (@OfNat.ofNat Nat (nat_lit 19262623752) (instOfNatNat (nat_lit 19262623752))) (@OfNat.ofNat Nat (nat_lit 30197919030635918827148015781593234603575682420054524522724581040565865899560543590400060842710426641339203896790517720727474335237667345738516461665747817055695679514152735465539731857923244990334548928794040570508899780929416292806355450985603663303086149995679722900536534095631043593951326532244888451154218171405045814595378797694252154258127138968981491177852456197251137911436765260933775457585869840607263466297378705820860224096094998553055892338454711492684105378224208607194546633439175873267252578425351045622409805416358126614515143812061359392329620688123263664604389053206633805705524400735355640194299166439135769981131204684293779349263702200408407593097586233879402064774292047314577608222174329254992081304355821179219241578054800793320930353784829070708260950131353310051220574629510908942379095023885625928351415279868967944972491860715607474835353495740490892653791330748487261549935864259796724769313619845855471247426940635957020669418532722163848905905786550938476179117525278738984978655061460392406161008102603327129691947024936556601536205470780066073309320531532652127647488477112137567701665918418430393816139512618214911904306473883788857681292474508677067655425028010345762413584664989781474894126612882490821585881324404310322759806698252393687733317100660420645308861218582649286007377388422960520788978580903436602258592401724974364383376537798276526482875314045366461247007739217993827533565446541066858627302276455484961195214139654227649001958451810671118186666085136227757400938305498487907608283376668998367799862275033799662945746907961395820315324108778489272591281956507282620140227516353610405443245725912258854739202142229314034911809437788999312647766385138768262380842634617243363674541973827201545514049804233224025848118082597562459926571078994227417747915265269590694650393210023972499785862355664671679370471654182317020097714969706576563148156623415481256217232226563987790910449738417435317121020378095998352486534698762500615251017465398945999208632039852966098237160823060375356054648155059739158574671497910083377488382031023926335193834475742321138355051830357371721741513449602424502612647888085273587259650558373249705565596531278069322422016436731880596392373051538094306272338793106992016491075107357966848175508000394284352466493569890831704411459772341948760620084371745576375958519619226059409438401317451920699920817958694262148092253940832813251180451984213741294173954480149445339320359680676695066159469825248461092140895915185160409525869558111198162028515863752800289338639555474638683588571317477001144845908818603336414759906480911911573131406101662154334649467004877919820821461044668258734938799321507283978344059148581949142672921565162213534292184842345995415374761047494170263000496701638361818545981320776700349170666925267097298883013625965025458982533272458231812) (instOfNatNat (nat_lit 30197919030635918827148015781593234603575682420054524522724581040565865899560543590400060842710426641339203896790517720727474335237667345738516461665747817055695679514152735465539731857923244990334548928794040570508899780929416292806355450985603663303086149995679722900536534095631043593951326532244888451154218171405045814595378797694252154258127138968981491177852456197251137911436765260933775457585869840607263466297378705820860224096094998553055892338454711492684105378224208607194546633439175873267252578425351045622409805416358126614515143812061359392329620688123263664604389053206633805705524400735355640194299166439135769981131204684293779349263702200408407593097586233879402064774292047314577608222174329254992081304355821179219241578054800793320930353784829070708260950131353310051220574629510908942379095023885625928351415279868967944972491860715607474835353495740490892653791330748487261549935864259796724769313619845855471247426940635957020669418532722163848905905786550938476179117525278738984978655061460392406161008102603327129691947024936556601536205470780066073309320531532652127647488477112137567701665918418430393816139512618214911904306473883788857681292474508677067655425028010345762413584664989781474894126612882490821585881324404310322759806698252393687733317100660420645308861218582649286007377388422960520788978580903436602258592401724974364383376537798276526482875314045366461247007739217993827533565446541066858627302276455484961195214139654227649001958451810671118186666085136227757400938305498487907608283376668998367799862275033799662945746907961395820315324108778489272591281956507282620140227516353610405443245725912258854739202142229314034911809437788999312647766385138768262380842634617243363674541973827201545514049804233224025848118082597562459926571078994227417747915265269590694650393210023972499785862355664671679370471654182317020097714969706576563148156623415481256217232226563987790910449738417435317121020378095998352486534698762500615251017465398945999208632039852966098237160823060375356054648155059739158574671497910083377488382031023926335193834475742321138355051830357371721741513449602424502612647888085273587259650558373249705565596531278069322422016436731880596392373051538094306272338793106992016491075107357966848175508000394284352466493569890831704411459772341948760620084371745576375958519619226059409438401317451920699920817958694262148092253940832813251180451984213741294173954480149445339320359680676695066159469825248461092140895915185160409525869558111198162028515863752800289338639555474638683588571317477001144845908818603336414759906480911911573131406101662154334649467004877919820821461044668258734938799321507283978344059148581949142672921565162213534292184842345995415374761047494170263000496701638361818545981320776700349170666925267097298883013625965025458982533272458231812)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece469_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece469_q852_oai
