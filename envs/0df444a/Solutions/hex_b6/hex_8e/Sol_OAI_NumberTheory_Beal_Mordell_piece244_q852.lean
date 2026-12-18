-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece244_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:26.349438+00:00
-- url     : https://prove2.me/submissions/782cbe7a-51c8-4d26-8e49-79b5f1c8d1fe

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
private theorem piece244_q852_oai : Chunk 7567951656 7568549088 :=
  certify 0x1a19a23a79a9bc7a846281e665bafb94fa30cbd003f67ed5d369d5cf5f9728aa016f34ec6870a5b2d8f4a04899c23009d484e581bc2c6b3c526ab0377698b30bd497ef446e21db6019e0ddf693f657cebeff0d2a26f1411121bc06fe2d2c84d1f864f0367eb735cd002d31d81b3f5b9ae6801698ec0141cc1dc65c29e5ed22816ed145958b8630d050730771970a797b48a026e3131a93e2ab8a3ea8a6c94ad22d1f807649c786a1f757744d4c41506373a481e1dc09e5525be26b41003a5d295f22718ef2560a24ad819b0d553a9d28f24ebd3b0a95be298794a4f1eea8807b4b56a95014bb23d9363db561d3548b62a6808c62b87bc528b0ab48b6a668712ba3d22c40ad80627b2a788a875a4ebea93f208c422c21c30328ae90a94c52c00bd4f12315cfd81826280d49223ecb09bbeb9005063f7f795d0bf4df0c6c26d80d49223ecb09bbeb8f4effcd2c2ec1e24300c867806d367c0739a8e0effcd2c2ec1e24300c867806d367c0739a8c41d4b36b286af9e5098a07574a8730a2a2b0a81f77b61a09d1b82280be19b053209c6e8dfa9ad34858f7a33053fba002b948f21b28e6e3affc148929140003bffffb5eac54bb5ba221986cb3403b86974c888ee5579fb9601f0744fb5c0c9c1e547cb01699098e89e049836faa58020b3bc7e2a0d928558c901e1cf691da4b6483a47f9a016d44011046324a2cac702291d9885dc580d0105920130fd080d6d3574953b24073ec0f1ba225af5f7a19604d4e0e8b571355407792404902c1464d533507f38e012f11e2589d6094e402ddf65989cd49cea5e280fb7a6fa5da87a6de3c49021c898b0d107dd79b8204876430b3e2c77a4429240cd7df0390ef607aade2814b7c11bd98aecb13431c0f019977a3cb8820778603e5c1ea19c43365a1c470274f6a85b2293ea7a16380f2c800419a13b2a4d71c08be0cc21d7f327d12628043eee6eb37d84c94f0c01b7165c079427c5e98606bf5d409459c26236c303274f2fafe0e8b24da1807a6066751978eb62b0c002ebfeeb14a522716081e034d1ef3d5fa82bc1005aee5e4e08b52471f8119ad35629afd47d6c10287cab7a7b2c47a0c82017a18f1f8e85bffbbf033bb1d7bcd4196bcdf819ac22bb52b533633d592c06fb9296187329d6b8ce480f727445f9eaee05c6e5cd023e1ef5ba77bfbb35f81bf9404ae6fc5f563d007b1d4abf666446bea192039745129e991d9ef3f039c2693060e09dbb08d920438282dcd070f463bf01f68e325c5a0147f7a060015018300b8f8bb025c88f1cbb01646f56c920273f39b8bd4bf4a884300f5d189b958b17d387238061328af8adf7834ec0efebb7d02b0e0a5c81219529392c64b68a4c50280a6f1dcc2b8277206005373446d0b1536c300c1f74d549369400c386a5aa013e886b502a95c8e3f5edf7aba1fb0eda8094b45835bb189708318c475900c8167781af8ab171ed3b8c06302ec3cb2f5b334026fda42a40219543d8601a5f845b187ad11d2b33340349c7315cb5d49e5e80503830bc365f5123551c061ef4bbaa788bc737e0641da7efa7f8329e27124042468b33a2a92876945adfae0127940775ed4f2d3b306d416c22692d6fece48072033539dd349cd648ce375c09b36d050b647c5a76bc26ad83bdcb846f051c0e663e3413c25636e022b433b226f09f6a74775d3022e5845b74ec19977478fae76580b279800c902fa1c55bce72bef47a01fbe60f262d1db39c7b79d3007b5c271b0f4b61d1f82e68ddc09f6b3bf010d9c998bc15783ba08a05056a9d0883c8b2e205dff289a72f3de49638058261c71015fdb0785e73c0aae52cfef9e8d86d24eebf81663dfcd594500357833457df484a98681faa01214357a02cf2933afb4b7ef654eb8dfc5d82016a54b1ea47260d40800c18001a8000480001800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7567951656) (instOfNatNat (nat_lit 7567951656))) (@OfNat.ofNat Nat (nat_lit 7568549088) (instOfNatNat (nat_lit 7568549088))) (@OfNat.ofNat Nat (nat_lit 25127817918645551198260844159349874535517461893834287131435969704626986818473307888310529252869217737717291060711965435955608982947171249574776130673967479203924688131859521250596437283364320235976190721360493820695140491853881721498275032199174763143232025024900693349725903701302809595469780595378974412029308032855766710527729064009997363799847894292897276731380976554861131383396171033179386983500198757868546147685497974432390169828762791763880913669604382564030370171842747532645753964900471664426692075752926107304510259215222482495384223808551056227299653637877304251548357454169619930813896446969441381990339609744548203889595613208480483101658477107789312204433218834012351858055233078849833700683714324675469385287013233229430967052861740700105951487608305117738886585179320725473286476684125133607937126291127108292930577091232052336420962447957778158497789799318015969590457165367063546107684083921977596625670739983813932581434136385816523143514638097852781932128259950943631311737169064190927319263320839384097394379068521824667619779845440894538349596223046262931081174571398058222418957114609140731411533881149063997841768715941820958066701886653108944249912638827403021861815767587128701369511604213327197564470486691221805066276501476029660633264869048064637910321124459649430735706983437577506377117159538753588030119668066298499996859389086203627760758216309298410660257798995591805257978038512876716967027634716105626938960079220921101827379655388605877449369423231479497421617495426113718605606780295105842902767055669355527217034155231637031825511048771587479158883028338782639919175754375933333916040236316815788522520801355222397410449545884861883463067657972202441299406073902590787142877881209140146893743964510729328944698770503495102756781605512678842696703337408711289978860810348830251618504838388329398891943154099548772640721275875891952316510797558807091670661168764814771004059866563947725768936711115040157964351321111037562539108278749950073456926100643293860119588505491451204573772027361906829721501811185418411784423329237315030761825983403586333337449645369166409813482804365765466840646561858001017868662367755757100096482954543579520706036297855468552305147974863470594289670605678891528337619264974776536001449750150612655599395158747601145315270030228264589359840320248671559908961598261340436674191554682544267553978709799131655202595091353664311599764911428080947555777327275194925886738379093022796615229724376553943257392028911815105120815953390473069847440310955680294522922694932450687950321706658452621258456503366988498475077719846378834887569521578604565905337734579317382452617111791841936759662956621440981045494067759315397999782418077372491743172835098730139553095182632972988904924472746731852530573315687102396766056828321627795225987787790799638571429973446334739533361605095362563162348501884780477149533091342129776158815703036147738683485204478682539963200598353346178006603118443944135084121755191068069531753913874681770045415780045564367174734046139250991873386740898997023070179146810439388428737187011867646725787223208303323846668871541637110311139540748435763002698655241228448600565035096511411984624616495736589491179331546477451497149279151175729931796115416398731302777922461674413931175394967842990711623401748255342424358314995712870450088723244122113) (instOfNatNat (nat_lit 25127817918645551198260844159349874535517461893834287131435969704626986818473307888310529252869217737717291060711965435955608982947171249574776130673967479203924688131859521250596437283364320235976190721360493820695140491853881721498275032199174763143232025024900693349725903701302809595469780595378974412029308032855766710527729064009997363799847894292897276731380976554861131383396171033179386983500198757868546147685497974432390169828762791763880913669604382564030370171842747532645753964900471664426692075752926107304510259215222482495384223808551056227299653637877304251548357454169619930813896446969441381990339609744548203889595613208480483101658477107789312204433218834012351858055233078849833700683714324675469385287013233229430967052861740700105951487608305117738886585179320725473286476684125133607937126291127108292930577091232052336420962447957778158497789799318015969590457165367063546107684083921977596625670739983813932581434136385816523143514638097852781932128259950943631311737169064190927319263320839384097394379068521824667619779845440894538349596223046262931081174571398058222418957114609140731411533881149063997841768715941820958066701886653108944249912638827403021861815767587128701369511604213327197564470486691221805066276501476029660633264869048064637910321124459649430735706983437577506377117159538753588030119668066298499996859389086203627760758216309298410660257798995591805257978038512876716967027634716105626938960079220921101827379655388605877449369423231479497421617495426113718605606780295105842902767055669355527217034155231637031825511048771587479158883028338782639919175754375933333916040236316815788522520801355222397410449545884861883463067657972202441299406073902590787142877881209140146893743964510729328944698770503495102756781605512678842696703337408711289978860810348830251618504838388329398891943154099548772640721275875891952316510797558807091670661168764814771004059866563947725768936711115040157964351321111037562539108278749950073456926100643293860119588505491451204573772027361906829721501811185418411784423329237315030761825983403586333337449645369166409813482804365765466840646561858001017868662367755757100096482954543579520706036297855468552305147974863470594289670605678891528337619264974776536001449750150612655599395158747601145315270030228264589359840320248671559908961598261340436674191554682544267553978709799131655202595091353664311599764911428080947555777327275194925886738379093022796615229724376553943257392028911815105120815953390473069847440310955680294522922694932450687950321706658452621258456503366988498475077719846378834887569521578604565905337734579317382452617111791841936759662956621440981045494067759315397999782418077372491743172835098730139553095182632972988904924472746731852530573315687102396766056828321627795225987787790799638571429973446334739533361605095362563162348501884780477149533091342129776158815703036147738683485204478682539963200598353346178006603118443944135084121755191068069531753913874681770045415780045564367174734046139250991873386740898997023070179146810439388428737187011867646725787223208303323846668871541637110311139540748435763002698655241228448600565035096511411984624616495736589491179331546477451497149279151175729931796115416398731302777922461674413931175394967842990711623401748255342424358314995712870450088723244122113)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece244_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece244_q852_oai
