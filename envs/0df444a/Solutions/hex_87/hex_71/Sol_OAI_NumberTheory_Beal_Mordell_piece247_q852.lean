-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece247_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:32.357262+00:00
-- url     : https://prove2.me/submissions/e6d906eb-656a-4ce5-a66c-488b7b379434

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
private theorem piece247_q852_oai : Chunk 7569175432 7569755152 :=
  certify 0x307b2585d79b96931be49019b902a8d34757c47a03758399b7b09ca241c54b00eff396564fdb6a9d803c8a2258ff0b8261c11c037c890680eeae7a774a668187dbb0c992f8334e1f054b40bab9d28d421801f04672f1bd9a2fef71814c0c30769e519385dc5de967f7b46771e0ecc7008a7819d61b48d98df3f21aa0074740c998878c3acf56d4f037647a5fc38e025e52876e9d7304e40ae06a4fab0d6820632280a5cd62efaada8d8ec00e3dbdf84869650531e5ca60394f89a82158b3a409ea93ae2b0d110a8600afd633b0ad429e3b03115936be5ef204f68204aefcd83249b3e53b003ca7606cae6f9b3ba7ba78036ff367fadfcbb69ae242c663ab180f1062680e4a53ab1e88cdd19445001414971c0740c88eb1c8a203164d5d6ec642edeae6f3ffc1e8ccc513b09a0122c53c4a055ae3704300afa8a4ba96a498ebf625810180369fbf60b0d10ca5ddb5305a631316920228d9e55f6604af3d4300af4e0bd13b66ee9b8e08a98069bf4277760cbb621f7d54442a7d19ca91960121c2496ef05a6ed70403ad9f448b528d17cd43f6880c5b249dcfc0ebb337fc08c95aaebfd6786061b2af1bd809a204d04036fdd7d12413f1b6f3385a603720401e2cf5b1ee3b1b10b9036e4abffb7e02a0016e6c6acaec9dc4001a759b15a49f805ee44129e52a8ad51aec255c000403d16bb14a26dd92a6d2a33cb185fde7b240ddbdee8402aa2bb57e028301358c936887a115b74a0c0757e43149675667d200b18848650cc02b15bb8a6543437bb709600a41bf9806c720d3b7acdffbc72ed753b6a2806e9c458224ae71bcfc026af00d5e69809ebc6ea6810e4c7e613812cc05a8f81aaaaec2fa728a0248aaaf38b4b4af3b00250c70e88af6b6377119a0211927861d12ac01134a7da330b491c8201803cc9275a9e963b00d5e9bd44de0adf11f805af26b5ca0c0fa7af37b8e1ca490d9f9a01f0589d704470ae4f4005c545687e551293737e8a601c44fc23194b22d371d6f37cdd14e45c8a919600840531d85d4013a7c02915403c0e68f183534d575f80e96fda345220ce2c4634407b623bada7cf565b12d8f1e5eb0a199a9144b014b8d9f6b6d4aa4288201bc32c59f4830c4023f43f27c5ed3d49b6280d7fb35dd1bf430d83b440dd66749a96328920438e7f362f0a2e349cedf79e8f362a022480029b3604688e62b9b1b37d5008ca147648191997a3bcec7a68d2c8d87157fd101baac3282c209596a7fe17cfb982d2d7750c02da6270a7139023baafc96ac81e39287179adcbbc351105e4c8eaf942c9a48019f7e2e4549af1f17f98bd2a7096c7e0155ff53e80d8b430b4efd6570213487f36df0b2471e0f2a0badea339c71ba24b008d01113d11615dcae41d781a4aa2fc03caec5e080b83592348530bb60583c59f186f53b2f0ba7e904a088184ca47f9a06692f8599a92f1a205435e88d32259aa4802e27e9f089c37d3a397cf550118a6716016fae9b76735b02b65284ad576d8b54c0ce1d06c1cb5966e6997a3f35477954a26c9006b35a5bcc6a7c4c5f802386941f2480eb0891db735c01cb85ad53fa6566de0501ca705e83ee37e7c5cf02168cc540556761993a365cb00bd2a2c7c3029e7d1146bb515c0012bfffff31a24902b3bb1e96b32400407b524da74ac897f248180a187ec442c5132431c03f05522680da2961cb8e048a1e84748028919e7140a980ffd67f53a074e080185cea352cd8c3d2fc0800c1800508000680003800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7569175432) (instOfNatNat (nat_lit 7569175432))) (@OfNat.ofNat Nat (nat_lit 7569755152) (instOfNatNat (nat_lit 7569755152))) (@OfNat.ofNat Nat (nat_lit 4789477972044467109165268662708071076832403489851222483595157504525439393548340750316995286002551847127785697602420629920046895402727365962390726002471724633644695056830084527510683263424548997044806965736221471939044143483129946582848561289331376940316203815080486301457302644728857990720970009429877849395224568701364249372711261042461109505092878983298483932244790502843228674650227398097192308250346615773037813399901729849969239970506388817181211173761912864902708354495265091369514353432885290012803481569481684501116301774761666196199984154454990311745264262815175815092002092554473173725614367390411542474499642151954505650401627233499909278892283872825784870189429165339723907207826677917405094213099779225025313217355987755985772286938707908194397683775973825084423932791334664310593772997217513984203314389980096575645731455928128708360104736021367212664967108365928203905050032784081514608954559740669281663931856844511984403849975283439659442784115866297408109906799053517787854297599986286491494043377919713726501840294761070573608464331560463769468319483362806472951624225229714854043805354487632719557285921368060069700561172656725970326157302630541057163606065631520447685188690002544940103706884500965256253264676448770900402226206531618945340848346286550493970601946942078833095540724824087252222857458506024641266571702157458780299358150037642455515861154151632774123450007637425648376015427185770470019600771095678664083110747407110544857789432369152099602529876519413550356024859006744678570758930960595343237692412435893233923178471761234647522195129565246235427849095966414926585662949458106021900492877610433991528012113778385524673613233190006523238616054732931767870727059388502381952364104302924483837555748111354098301856277804899534552295504144275524210716321669309433087064107163217700823111685508477729270493252249942682186773451316574026745626317220119246201954627803345991381699692452565830123573619872280481504796276349696052765694574977851056173051461263136600093917731689614402857299733492156832754021446020230741828140468957316699566419107620730680031950933349180384104677034467316636511402249369175328358554455876455611460774859495477974281152686762741341549389174236781539686770342505988367556483822804303029176654999707862856285162557978633936021625526513125798379486386287435333158760030329001868934424876376992189783167519873225408315225534140961295161707233570259354888082280064478017841692176178996291558088700676224252791597996096162519887360265199993796341781081256317724163249725302124197728940043625945236942458016257239585600387854992479247700357702829565449057171354084626987748705276612675786820382268699314837867732954239944390036740349653353878006499335492725332073871847210912863676040583999828059699686896445885848270836410220196313809433987547307608407067289438349180509166177896498606893402384925623353914233047115712518464058444247427936076849036035791745325671586540272095498467744255801044648500212009577936989932273152718908245133351086591689273901290413159956149383690582491137) (instOfNatNat (nat_lit 4789477972044467109165268662708071076832403489851222483595157504525439393548340750316995286002551847127785697602420629920046895402727365962390726002471724633644695056830084527510683263424548997044806965736221471939044143483129946582848561289331376940316203815080486301457302644728857990720970009429877849395224568701364249372711261042461109505092878983298483932244790502843228674650227398097192308250346615773037813399901729849969239970506388817181211173761912864902708354495265091369514353432885290012803481569481684501116301774761666196199984154454990311745264262815175815092002092554473173725614367390411542474499642151954505650401627233499909278892283872825784870189429165339723907207826677917405094213099779225025313217355987755985772286938707908194397683775973825084423932791334664310593772997217513984203314389980096575645731455928128708360104736021367212664967108365928203905050032784081514608954559740669281663931856844511984403849975283439659442784115866297408109906799053517787854297599986286491494043377919713726501840294761070573608464331560463769468319483362806472951624225229714854043805354487632719557285921368060069700561172656725970326157302630541057163606065631520447685188690002544940103706884500965256253264676448770900402226206531618945340848346286550493970601946942078833095540724824087252222857458506024641266571702157458780299358150037642455515861154151632774123450007637425648376015427185770470019600771095678664083110747407110544857789432369152099602529876519413550356024859006744678570758930960595343237692412435893233923178471761234647522195129565246235427849095966414926585662949458106021900492877610433991528012113778385524673613233190006523238616054732931767870727059388502381952364104302924483837555748111354098301856277804899534552295504144275524210716321669309433087064107163217700823111685508477729270493252249942682186773451316574026745626317220119246201954627803345991381699692452565830123573619872280481504796276349696052765694574977851056173051461263136600093917731689614402857299733492156832754021446020230741828140468957316699566419107620730680031950933349180384104677034467316636511402249369175328358554455876455611460774859495477974281152686762741341549389174236781539686770342505988367556483822804303029176654999707862856285162557978633936021625526513125798379486386287435333158760030329001868934424876376992189783167519873225408315225534140961295161707233570259354888082280064478017841692176178996291558088700676224252791597996096162519887360265199993796341781081256317724163249725302124197728940043625945236942458016257239585600387854992479247700357702829565449057171354084626987748705276612675786820382268699314837867732954239944390036740349653353878006499335492725332073871847210912863676040583999828059699686896445885848270836410220196313809433987547307608407067289438349180509166177896498606893402384925623353914233047115712518464058444247427936076849036035791745325671586540272095498467744255801044648500212009577936989932273152718908245133351086591689273901290413159956149383690582491137)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece247_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece247_q852_oai
