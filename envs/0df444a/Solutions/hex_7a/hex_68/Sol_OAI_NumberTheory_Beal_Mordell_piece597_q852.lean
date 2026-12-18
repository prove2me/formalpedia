-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece597_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:01.645936+00:00
-- url     : https://prove2.me/submissions/df60120d-40b1-44c8-806c-172076a7cd62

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
private theorem piece597_q852_oai : Chunk 30485296560 30504538464 :=
  certify 0xb2b4343f89b6aa64af1404f585a28a67888b37e0265d73107e9c936d291400464129a0f24b48758605152879e37d4ca933040d51663c2be4c1da815cd1c6e885961fcfc100983a4ff1336ecc4b6a59a00e349822e62b1363bf0370e2827b8d47ff91ec658073ad61403c52319e27c4d0384fc2ee25ae855b804736125e833b8937a9c9008fef8535bcffdc76ce380329093a1092ac05def1c0d99c9ca0c536a1376066acb95509999fabb6470173265c919983386382051a6f543e303af00a03aea15d032083069ee781b1aa6aaa38bb33dcfc02a600e80fb767047615f86a818a321a53beeabdc123bbbb211073722ff9606b8874f04c8cb4cbb00fc807414cc4369e128115aa06784030fbfd02b2f3876093c1109b63b76392065a9f2008b7a615bbf0200085fffea000adfffe4626cb0da02ab3806d165816781db74dbda9d8cb3c9037a05308c35ac908d58a0754f9ae807460d56f401f9add57449db673e081c1acb4fde09b275ec74cd00d910375871522d5b4c99a00671ff54c45682ce40c77c758cbc590d2bf8896022e8fa9c42d02bb8bf016e7325c8900e46f7e1810974322d36fc3b500901d2bbe110988d1e181ff75abe60c0e69c02c502000adfffe2000adfffde3ba6d6df8c4bdcfec96581b8d33b0632166b201f1c0ff2f03d041cb19613de48197467550717556ec594901c51c09be23bb39be2638053f1f86194a4da7d41026f343aa447cba1d4f8a0170efef647d4ed443040ecabf57ec1c9f055576481e3de60470ce9c2eec0406020300a8632a07013a1b5f3b9200b596b743cfb4615bf02e3b9401efb8aad78c69200bba75cbc6352bc83f02000adfffda000adfffd480d5a6838b5d66ca41658107951b398e4796a73cc90320b33b79858b56da196581886bd0f144fec63903600e57fd12542b19839205c4104f3c4f6619db4c7035cc3fb06454ce7103e380fb15fb8c2565a71a5c502d05a5a08e6850031e181431730f2e140f802c1035d628e3b2f05760da18194717c1041f521d100f2c026675198518c89257e025f9435323f3420a0df240f20afac1581193b08bb6681eb8f8121fb70560bd03840fbf70b50c4e8182060303be0c39912d45304f8201ad074670dce71948c3033918035926597cde218065ffad028a6c2b6f6c500d6d16adc0e8b257bd8a00e528c4f7176d41af40211707c48189dd776040015bfff9c00163fff97c6c68ba417f99f150408002d8001c7fffd7fff380004800028000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30485296560) (instOfNatNat (nat_lit 30485296560))) (@OfNat.ofNat Nat (nat_lit 30504538464) (instOfNatNat (nat_lit 30504538464))) (@OfNat.ofNat Nat (nat_lit 305198781881073095360963472511582163186340577458246995542971501780269660919498248775100057966163203964349974617058238621033098436080282232343802340194134573438517960998311739389588640997062062527418703616311911408726350480801572953269086446509975660779922727463320520844684398232182040665589756484397002097124581524470898045996868912682229383884666279826393420865223330550426750580729418743557237859529925943629454123543816008137378250136878765598908740452148366894025253212215091766194142688696536455494137404624937860659209871573096885973267694153571641740635264433011203325232149749471435352669665995640245287398770225149014298104879146585874305981554251056838133134358627454007001788471581585219857159226613991472904458041394588304090913737936021778327113737376913069156366477452198745496189105023472348630472618857700751434145007037345145468071581553144121970378991717030545542971825380249793639630353595987391088525746772641842105724112169466993247420166783962129237569656253921912069219453441247051547852192365537784424080564401635629188188935101407253474236642940375683848507859394501512856367538814881491295479724816527445576277599787279325825996783510849601749639399145672775022013398231897107754871756961057326072763246649936386922152697233197058436211078942950165211904815005538917227539192343208492469950154481115113504725665166088792879584094243439953364396757330062367805863445813881088293445157417837566722853676182042226291000242745198160987368154086804570474960523730685886323594364835050454569904175610180029199180603576287180058918789823958178850725370128327040477355531637325307697049573018616848940013466228222344751659748597252210356526173049438181432795834863292061629703953817589915592465373458248828220014939356378756478514399671796688135201371482584133228968615838394477473464559517264375881222571860246364486006645990787632718543883605999462022106061662104296214635161398095719369133305620687429467060868717759382497186623509675287170966057328148592146901109582462954480773297644187479691159486269222694195207372579338240312007585409951923347555941536362712771218309233123875176141855262636912657815337140149013381169259561316762013672762810826759) (instOfNatNat (nat_lit 305198781881073095360963472511582163186340577458246995542971501780269660919498248775100057966163203964349974617058238621033098436080282232343802340194134573438517960998311739389588640997062062527418703616311911408726350480801572953269086446509975660779922727463320520844684398232182040665589756484397002097124581524470898045996868912682229383884666279826393420865223330550426750580729418743557237859529925943629454123543816008137378250136878765598908740452148366894025253212215091766194142688696536455494137404624937860659209871573096885973267694153571641740635264433011203325232149749471435352669665995640245287398770225149014298104879146585874305981554251056838133134358627454007001788471581585219857159226613991472904458041394588304090913737936021778327113737376913069156366477452198745496189105023472348630472618857700751434145007037345145468071581553144121970378991717030545542971825380249793639630353595987391088525746772641842105724112169466993247420166783962129237569656253921912069219453441247051547852192365537784424080564401635629188188935101407253474236642940375683848507859394501512856367538814881491295479724816527445576277599787279325825996783510849601749639399145672775022013398231897107754871756961057326072763246649936386922152697233197058436211078942950165211904815005538917227539192343208492469950154481115113504725665166088792879584094243439953364396757330062367805863445813881088293445157417837566722853676182042226291000242745198160987368154086804570474960523730685886323594364835050454569904175610180029199180603576287180058918789823958178850725370128327040477355531637325307697049573018616848940013466228222344751659748597252210356526173049438181432795834863292061629703953817589915592465373458248828220014939356378756478514399671796688135201371482584133228968615838394477473464559517264375881222571860246364486006645990787632718543883605999462022106061662104296214635161398095719369133305620687429467060868717759382497186623509675287170966057328148592146901109582462954480773297644187479691159486269222694195207372579338240312007585409951923347555941536362712771218309233123875176141855262636912657815337140149013381169259561316762013672762810826759)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece597_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece597_q852_oai
