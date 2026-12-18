-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece428_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:17.394356+00:00
-- url     : https://prove2.me/submissions/4f6c3d55-3a5f-4458-9210-07813cd3a562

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
private theorem piece428_q852_oai : Chunk 15504443436 15506904972 :=
  certify 0x159a1b6393206e19ef8606f6d8ea519b97ebf704054e3a4bee931a96e04b573e287cbc8e54bf01bd3b35f23dfd11be9d49a04e4e0ca9dfe6fd37bf00c996de02e07660ec7f99a0691d17462b50537ebf03e9713c90931c185df806d32a549d853853a86c90344f1572c20630cab516581199376b380cbc7abd0042cf8127dbc5fb4e7e3816430d54f07a8b2b900fc6b7ce338e4387204e36ebf19934fb5aec30294ffe549f648c9f78207f10fb696768fd6773e4b013f06ea4826ed19c75717e6b81dbd6591636996adbc951697cfc62fb5dc96d96060bf5780d0e349033f012d3a1e32c30f02123b5e7806dd82960c6355b4e91e667b69ab4e2ef382053c83632f5c6e7ae404190c2ba74e729a8c0639e030e22672ac06aeea0d4188c264d139d84ed9a07c980def453dd83bc71404d50412fa4ba61cdd3ff9e00824b6472d12aed9dd2d4403fc609866249201ea3725ee2314812f040e020cf7ab69c854bfd1b5a70c6521b6a807f38c374ce93ca34d310e77bedda69ae88145ba5b81d932bb6c325d2438403ec43a6281b17a06304a9072abd031681416ad30176356c2581c85444a28361daf0fc359543109a3ed3a815e47256bef5a9fd84de5fc99e699ad9df540c25533a439141da74e291e260bf2808e76b1c0acc8e06dbf3229e97e06cea1cfe4ef7f7119beef551ff6d6aa7fe868429402cd5689051ce01c67135ef83734c0c18256b27f367e6dd483ae54c9e773b52bc302ca3e16489b8cd95d81c4cf85af2a91d46660da17585e8ca073183a1735f9fed27af56f85f672bb2ac854b4c0fca5aa6d3883d878009117698b5912991b1c0df968f0a1e480572a4746827d7c97df7c1df60806901ad45ec3b6b493deade72b7a206b3f3fcc50cfc2d3ce4dc7aa5523c930d90de681af31bb588b5e67d5d0c0e66b32efe26e7c26c86481c5cf36392a49f234405bdbd81b9c6b3df0874920c3e8ff5a170a4a2899955178fbcb00d7e6a2772840f69f2b4868140483db2eccdf340125c9ef924f8d7f278607c3b9936434c7634f7da67502e255ba6d44875b4f43c7522edde73ac2604ad947c79d7035b562d0cc5fb8db7c61ba4999b452c525230b3c035a4dfa5eafc610ae081ce6eabfbb935a3b4c64eef594c6bd520fd4db161f35eab627e2022d83327b76e443f07640f0b8bfb8e403d26dedec292f0418400765ce7340d09a8a9cbcac54d937b31c6c2b97d9219999e290477cef6c5387adb5bec85fc20351e881e2f23fa1f39a46dbe8002f7ffef800527ffecc0cd7f61c02d035c81b6a1b460d4b71e15fbb2c011d8947b684f8e92b22806c602c84c51d5f8182c9034bd07c20d2148d4a3ea5816531e3869c9dc958571c0258ff71cb32442291b8e06fe59322616a818ddcc701ce5b5f55ca52b0fde465811fcc49742460c69288b2c06c8fb420db7636b0ec8e01296f495f1ebcebba132401d1557ae99f0aaaaece4819af796698747b8583b1c0d850ac7ce632e9f8f18e01d151d9a4ad29a21d9470330d916370ea3f916b6380e67c4553ddd41d1bd01529df9ede1caf672b6380e2a2612696291d9af71c0e99c97a9141ac870c78e0664c5a1788e7833dcc30070e50cce499a0fbb18a01fe355857936ee33d71409958a35333c4260a162809392ffe727c10e228c501e1b7d0e9ce8ff8bfa8a019c9688f431377d27714022d3302984163ab9e0817722e3c9f33040da4100e13feb2b945875b81d3dc1dd844353baafc0e990555f8c107c35a0818b909f64e503155fc1034e6091976a15317204e8bf67e54147314bf03b636679caf8d24a5f80ad7fb3cb2054770cac5034bac321a09d4e355f8040e3bb7e4075426e0fc900dbe96d710adb6e45f8195cf4364fc240f12fc0c0a2ceee48c6fbc6ef8e057e3ddec8655d4daf408bd41b56d4926957600a87e006851bd6915c302be8d80bd8c073d7206e07bcc005bd2ad40d2e39d1bcac361306080739ba9ecc8c6bc0dfdc32181605fdb4d4959e06181f218d1873ee76c30148d9e92517dc47eb23864aa01d745d2cfa91ba36f6af048b9b906a0fc6119202f532c87912430b7f0fbb3d703c255225359aa369d990e33ba817d7a0e8bc703799af48e9a014931f80a636f96eb86d0250c634755033c091189d209a69e76d6375e631de8862ac701c0a07bac763125e6aeebe300045c8269d0a4618182dc1aa842fbe166fc080051800057fffb7fff780004800028000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15504443436) (instOfNatNat (nat_lit 15504443436))) (@OfNat.ofNat Nat (nat_lit 15506904972) (instOfNatNat (nat_lit 15506904972))) (@OfNat.ofNat Nat (nat_lit 1172190710278331990538175444401928248901351697525963660481297676688741669386269765813055667773564947043966068506405257187576783903730183349218631859654706381110212254539326767436564406859395740598141522815237493602948486040597462382754094743158205805515232526684732946879388413957324387196860398674436471302743777475939269524214764926006694429548040806567475000466068677175344414187655423055632973172644259273676645144261502948773291853443254855897913596474395241026791933612705066061843928650405635104070301101782368639988411688494622913255598823745372640229248407822530133667014763084410081765536013931509600999112978963856024046619995396223110484747288584771469093643994767655436700633473259432570709508209421013034648790503529261322607809511826376900398382137336795866536105597947820460986710615073708083288007633551119532623565883795229941203122488929728280285551779350698033706742345564449788502508744664313996979187419961829916951540348125002973456165290645724101962787553302791662724605589335480535661517028347126008319688499150574934898789350803076188028456409656793455611009315842611873217189679535681973486877951006223722637011385232837317057497605281202856296763216559573906475658978240086903559216597235351138995756856123373303127865332578241686863411205762996262311678921238768727035381340018866368370378212686247264502633685645726333486140592403115014978938960186132279129420289788156211389370794827176585159884377355528627281367960979151119041522464165417901389345888985630976806167565154045464241620069667101266308176431338259515043215005629769775093355297830014828833864612542460004689253900201063593901233569331158800323927517574430978354980699033763091868372680887173005962715587348946884991014180637667093608075520552525042133194233606918310341143732483184308091985811060633882609902026018811597869456336498731952083153614024291942015668912598425206428273694383993772105592219137780586441082398530916113849094652070578757955194922668949762561155914239381562439766309506654549064409187619927915873132806778839612742611690474864380756797518337461697828899689454863977756509111423330982083495584024666986327962901208660328954011750615845099846959998319426966216707754589217478650822952412861284890575239635564430411740947766045012188216132882175680859712823161494603692030247484840739247736781944904538271493034640352586809149338687318470507508946720484311484446154701434176195633621733345594189345996884393607950296885350361371996778044172295189514448429782897562774706468647283457742219526737562645585878880815858707181290979233312620350186277014532004308932085598094925780753550303231656976516647301916554540505900851761103701425218999428730365107376078611416909664859246351723348622068283510678812011497293609731449180521241594549645078463491820214455339340541718843824457306056780865982605488716155114628872446921479060295483010746822650777582849881672079398664689767276078243757047477389199550171836088858937931856992242278202238529492268255367469312264591386718555194827332267833033663035668816038265964981941563905884325749721234121293369250031623055919087854807483592006617238817970352395849674646727732203342158810099715794384990392944950978882555457938087789867930765619662206396302436096390744972228694442727143167824035952756091615835956950918667062854430743139552016710443043492173954739362438006691392357124034882926189058418037821555694150755137949453527875237926506282274434499295506399207239097305222108028321817963700707408317363107012516726183623934079679747975538800362972273786049873934706153789263963056746092020622819945341338721144920199096906125823853949710753630264729941645301838320144130190811433500852627695528297974665011578823583740024734560226686589613482710240108390157314982089133809528161075408431585902447666935718345023311891721068361653596050949016025354017605288272338069023329091587) (instOfNatNat (nat_lit 1172190710278331990538175444401928248901351697525963660481297676688741669386269765813055667773564947043966068506405257187576783903730183349218631859654706381110212254539326767436564406859395740598141522815237493602948486040597462382754094743158205805515232526684732946879388413957324387196860398674436471302743777475939269524214764926006694429548040806567475000466068677175344414187655423055632973172644259273676645144261502948773291853443254855897913596474395241026791933612705066061843928650405635104070301101782368639988411688494622913255598823745372640229248407822530133667014763084410081765536013931509600999112978963856024046619995396223110484747288584771469093643994767655436700633473259432570709508209421013034648790503529261322607809511826376900398382137336795866536105597947820460986710615073708083288007633551119532623565883795229941203122488929728280285551779350698033706742345564449788502508744664313996979187419961829916951540348125002973456165290645724101962787553302791662724605589335480535661517028347126008319688499150574934898789350803076188028456409656793455611009315842611873217189679535681973486877951006223722637011385232837317057497605281202856296763216559573906475658978240086903559216597235351138995756856123373303127865332578241686863411205762996262311678921238768727035381340018866368370378212686247264502633685645726333486140592403115014978938960186132279129420289788156211389370794827176585159884377355528627281367960979151119041522464165417901389345888985630976806167565154045464241620069667101266308176431338259515043215005629769775093355297830014828833864612542460004689253900201063593901233569331158800323927517574430978354980699033763091868372680887173005962715587348946884991014180637667093608075520552525042133194233606918310341143732483184308091985811060633882609902026018811597869456336498731952083153614024291942015668912598425206428273694383993772105592219137780586441082398530916113849094652070578757955194922668949762561155914239381562439766309506654549064409187619927915873132806778839612742611690474864380756797518337461697828899689454863977756509111423330982083495584024666986327962901208660328954011750615845099846959998319426966216707754589217478650822952412861284890575239635564430411740947766045012188216132882175680859712823161494603692030247484840739247736781944904538271493034640352586809149338687318470507508946720484311484446154701434176195633621733345594189345996884393607950296885350361371996778044172295189514448429782897562774706468647283457742219526737562645585878880815858707181290979233312620350186277014532004308932085598094925780753550303231656976516647301916554540505900851761103701425218999428730365107376078611416909664859246351723348622068283510678812011497293609731449180521241594549645078463491820214455339340541718843824457306056780865982605488716155114628872446921479060295483010746822650777582849881672079398664689767276078243757047477389199550171836088858937931856992242278202238529492268255367469312264591386718555194827332267833033663035668816038265964981941563905884325749721234121293369250031623055919087854807483592006617238817970352395849674646727732203342158810099715794384990392944950978882555457938087789867930765619662206396302436096390744972228694442727143167824035952756091615835956950918667062854430743139552016710443043492173954739362438006691392357124034882926189058418037821555694150755137949453527875237926506282274434499295506399207239097305222108028321817963700707408317363107012516726183623934079679747975538800362972273786049873934706153789263963056746092020622819945341338721144920199096906125823853949710753630264729941645301838320144130190811433500852627695528297974665011578823583740024734560226686589613482710240108390157314982089133809528161075408431585902447666935718345023311891721068361653596050949016025354017605288272338069023329091587)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece428_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece428_q852_oai
