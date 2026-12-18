-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece679_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:47.09605+00:00
-- url     : https://prove2.me/submissions/3609d8fa-9038-4d12-b8e7-bcb45754987e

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
private theorem piece679_q852_oai : Chunk 38464956624 38482972188 :=
  certify 0x4fff79f72da434e91263805da6321b694581d8c1008dc2b8e1ccede4a39a38174ca448863b253b90141815a341ac58ef20f45dd5cd00951f0e344d7e3add810003300016b7ca32523e4d28eb4b1c0a5480fb8b839e33efa8e0079145ac604911238430126f77ad13d9e51bb82078162f78c027f614d9c70381c45bc1e7f9a25d81fbb4073449795c4bc31c00b4de2a351a133567e009cd941fa4b6624ae14aa15403de868f5e34f996dcc0018c00053f4c0daa988f82647bab34027224ba10e6148443e09603fb1a181bd36a88e71dcb026bea5c6b6b6d7b4196381107b39f8e90accb9000b31d15666b5f4121a38169bce11c1111636ec0c2696bf84406612bb86056d04b4c50a64e280c3031c0220eb2a2b67d182067e64b7004ecb57cf040deec25a2414b4fbf10396064e9d1b1c2ac0f77d040572979d5de89126fbce480b6d2abf31bd5cdf5c149004205a8b157ef11f80e3807e496d1ea63ccd92fc027e216125e2634ba448e040ebe8bdb91e950b4f1407974c7e320245881a3d8e972476981971c500bcda453262ecc5d54ef516b200d87f39fb066ec3eeed0b13c4cee51ad38601df5fead5709bb3000605e910e28bf771bbd9a02af4bb776a3c2503f040497ea61eaddb6b7cc5648065f730870ba448a3c100f93ff4886ea4cd84dae5daa071c9f43337550b2e8e5a42481c3fd3179ae3802a893f949376a1eefc08002f8000838aae4c4888fd4351ea6681acaff8a6cd4d99d5345004f386edc6412da6b82016ef25788de5fc67cd3cb00bd3f67f51dacd8b16e3802e1243326aef46eefc09b417b0c0a8136f8c18e016a212649a0e489d3f02000b600018c0b8293bd7065a7a066581509604a83d7358727f1c0dd7a5b5d9179b2505ae48042c2e6abaab33809831c0af92885b2051fe4658601105ca8a553a18f36f1402439549c9e9c5318a73e680c99d3b0611074c8bd02274a141870203e4dcb9202c55948197d4246bb00667cc79d77fc0286e1807839f9323c0eb103c0384fbe1a75bb3d98a0660d28c2850a2ccebf00b14c07884d9c312aae3166b81afd6e761378830f2000b2000105d0c068495cf0387cc658017c449b31e94817ac1008a24e54b11072b09b638037f98903542761e6ebc90035dc01631adb5a528202980feffed55367f30403c5b218a8ca70b952fb96068535e58b31a4ba4bf00995300c775eeafc4a72580d5556efc0a6d754ec0f75e1b24907dcbb7a68e016f4be7568063eb4f400b87cd016e2d2aa2022806d53b86c093fc1d14c72c05b031c384ac28c47e0810005500004678bd6e60a18117e0cc9031ada872b5af8a050af9201f3769357b331a89bb1408ed8a471f1e1bb2fe628080fb8031cd6dbf8141026619657b18e8e73267e58071a1a7cc5b1cc62d7a92c004a329ebcd890c95e807bca5f6f06e98d5b5ec900ef519e63498be4fc61807914f31bc6aec1e3fc500fc38722bad5ae9037d5396b81d4a2f6f134ce4fb8fb8a50be1dd9a19f5d0a69a0674404b6e68e13f4b04080028800098000a8000280007800058000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 38464956624) (instOfNatNat (nat_lit 38464956624))) (@OfNat.ofNat Nat (nat_lit 38482972188) (instOfNatNat (nat_lit 38482972188))) (@OfNat.ofNat Nat (nat_lit 112057358373051810441310143580273202295944028496714809966146621924154800146603460019982484276833860915598756840393852949688562626905268656279226822051851367304135076418791210055169490128476075927548312106877112616640981372838045047278534525491640104111713595311945682981142884539465357333403549671427108397507680709477624788137780439315031993289070501048016081082004260696439527207745154454053787640262888798512377498659754977069824692298951768938983759302364024533445105109206632282494936001033367403656168109661915088976923357779046467400745710728708907183229109767417823329440916629115950337260239693647303052228073806189330199665695072876739451317390839990736240340332437512298414799917994666248952000575139749386378694539523357328577700687308003472798907643928582168228753753993567920248398370537700993675177688420500315600520132166225918644908753402763961067706024405314815943558018542974122297583445354518298255320120837899816522232082136615319249575073831564337706203693565524132403659872557269561240282852566572366696224703874647405905796937041643735663093385187504824133122283200883203478499602270000855408387978145953681469945457806562703746699943571077321018233986957588466014224585161325421933359473168659509845632054491773514720206941789547127769661936136619813714217729741002264044961906682436112499462568863978937526143064680915022195523997840430116610317066550151257167909962870831905967114570614690480851151106885341815833231752472803455314043073714452263310167449575253744355002405360124770608423469690881252419513953744793439374795275857665449741010206731495829531890298542031358436390305000887373340643853955399303366758397085140558979628763589179101952018709426612282762585344455868334025605529410461878070431329634818221104857059459367371272314770856233441168229943171398397029575033284310318442550814371249800449610580508486700157612121707920300862948629865948879332977968445557173645190617368702684528890144836626437577987823381589006480250307815460307397478713262337961321419123329712851216839510431174747459781289586677391318772194071147821893386100449125770693080667387517918985528714619857440666494032100551762469272008628857735738935994556847516829655984722885611421597946553767796966659592421958666648214577932011114732084400425102100331994244435258413352183253988163851960248992516744746148366819031223073433744572274716895578440046356145767337051032932043314381728705533154298959018702031936087500606760327805897668262448429250438544989918486358894860395235982664403665103222017004265452888414737697098064323998536276585645485443473609635314423523881213398887867954609736316651692775673449939424776737943565106113679030304086272848684970934281) (instOfNatNat (nat_lit 112057358373051810441310143580273202295944028496714809966146621924154800146603460019982484276833860915598756840393852949688562626905268656279226822051851367304135076418791210055169490128476075927548312106877112616640981372838045047278534525491640104111713595311945682981142884539465357333403549671427108397507680709477624788137780439315031993289070501048016081082004260696439527207745154454053787640262888798512377498659754977069824692298951768938983759302364024533445105109206632282494936001033367403656168109661915088976923357779046467400745710728708907183229109767417823329440916629115950337260239693647303052228073806189330199665695072876739451317390839990736240340332437512298414799917994666248952000575139749386378694539523357328577700687308003472798907643928582168228753753993567920248398370537700993675177688420500315600520132166225918644908753402763961067706024405314815943558018542974122297583445354518298255320120837899816522232082136615319249575073831564337706203693565524132403659872557269561240282852566572366696224703874647405905796937041643735663093385187504824133122283200883203478499602270000855408387978145953681469945457806562703746699943571077321018233986957588466014224585161325421933359473168659509845632054491773514720206941789547127769661936136619813714217729741002264044961906682436112499462568863978937526143064680915022195523997840430116610317066550151257167909962870831905967114570614690480851151106885341815833231752472803455314043073714452263310167449575253744355002405360124770608423469690881252419513953744793439374795275857665449741010206731495829531890298542031358436390305000887373340643853955399303366758397085140558979628763589179101952018709426612282762585344455868334025605529410461878070431329634818221104857059459367371272314770856233441168229943171398397029575033284310318442550814371249800449610580508486700157612121707920300862948629865948879332977968445557173645190617368702684528890144836626437577987823381589006480250307815460307397478713262337961321419123329712851216839510431174747459781289586677391318772194071147821893386100449125770693080667387517918985528714619857440666494032100551762469272008628857735738935994556847516829655984722885611421597946553767796966659592421958666648214577932011114732084400425102100331994244435258413352183253988163851960248992516744746148366819031223073433744572274716895578440046356145767337051032932043314381728705533154298959018702031936087500606760327805897668262448429250438544989918486358894860395235982664403665103222017004265452888414737697098064323998536276585645485443473609635314423523881213398887867954609736316651692775673449939424776737943565106113679030304086272848684970934281)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece679_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece679_q852_oai
