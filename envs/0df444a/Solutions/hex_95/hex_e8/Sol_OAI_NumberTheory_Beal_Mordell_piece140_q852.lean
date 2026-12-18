-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece140_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:31.998804+00:00
-- url     : https://prove2.me/submissions/e7a4b8e4-6398-4189-a7da-f32e4db9c4d3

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
private theorem piece140_q852_oai : Chunk 3811145144 3811480584 :=
  certify 0x8d969aa59bb726302d47023cba5552b87eda33c8a5815ca4ee747bf14a8bbac901e27d7901b105188b0392000dc6d4e7d5c659abf0197bbeff3f17c8169e18193048fa7ad4f6c32fc09ac54e15fa1d4ed0f86051eb5b64bea320517452408b5703281fa82c27331960434ef5716c0d71123040c06f354bb79ba27b478e052aa3f7327312803b0287c90c62fea0f6eaf1a5809aa832b2f62274c01d1c0b974c1aef44263d68a2810b8ab186ec934399b450203cc0479c7f1fba9e180b1113a8a9a502ebb79664dcab73e6aae9a049a5dba1a841b9992f14070ad18c0294422e2de1ae5ec8159f45aba8c40aeb8f7002fca55cf310e6fcde581220a91a1b5c044d0c1026103fa71238e0cd4f63816ed6ecaaaf08b87bd02d1555dd3e6c1dc5d0939a07339a7a8c4c3652bb01bc89ba8a04c7d3b1859a3aa058ddabaff887aed39ad67f92cb6d2d6936a496051b45b1671ed32befc30274c594e7ef590862440c292dbe0d581eb71ec5e0c5b5f6ec6336b114facf30e4122839ae0589f8c2f0ba6b2b6f2bb4d5295979f4429ec367bb6a1a33e7cf859f27589d88e39e3aff6da2ddd79205459d9f032bfaec5bf79a4b23a7c8700ab65819badb521dc3255aefc0991480e174630159b94b1632ebff0a5ca1225a46fb3f00d26e6e24cb656af4b28eb229f2ec815bf425bb2971dcdbe9eaa49c5f3ceaa3d0c38a8a98ff5109288a568c3019da809f35266e47bfb557278153a3ff5693002cb5bd4127407441ad35416481669f2055e36e44b2fc09db84cb3fb577a45398e03c437f4964d874f2104080dd1bbd096a53b0c4a6681894d3473683a070efc053c53543a99329187e064331bb1287dc08184302681ac26cb8f9b2e41664596dcfc3e8c7fc1d99fa3d91122c625d082a579e69d2300b66a80bdd9b50e182708b8fc4e12ed66863d11e0e18132abc9ef999cc78579a5fcd6f2ba934cf01766e6f645ecd637d0d1ad5fcc2f7f461fc257023f49fe0c2b0470479ff7969a3bab43b45b8f140852fa67edd3127204ce481cb3e603b2cae07782f1c0a1556730c41c00406de481ccd51970bfc4d3e98b1c0878561572bb8f39760770e7cc2a38802dc0ac701a66968fe58077ec7a07efa6b88db4d344a8714096d2296877e4ab3c5d99606cc952ce7d5dc0fc91f2407c94b7f39ce5d4d1e924806f30ff4a490631195b72c0da09a0278f812165e80979c33465d27d3838fc9026bdb75775826dd61f81106b3c276e23c7d94f7cd0224537076ef0c325889e5804aabb77f7a0647ed3b49030aa57d9ee3eec52685658055af4e7ae0f41004c272c06b4bef269cd12f1f7e0400c53ffff97ee885fe3649c19d4303a0590716aa1abbd39892049b7a31bbf05e1d8c5b4b0258581a002d83c76b0529a05d5f01d7ad9a84f64b47012cf6686dc6c0f5d3820493b317e97db6ae8ec34b0247f474c25c3ce1cf046581183b094da624e0150f34d020f2a095b7db5c7133b92055c688e56f33da9c5040801a48015f7ffef7ffec800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3811145144) (instOfNatNat (nat_lit 3811145144))) (@OfNat.ofNat Nat (nat_lit 3811480584) (instOfNatNat (nat_lit 3811480584))) (@OfNat.ofNat Nat (nat_lit 2276719067156471001776159738943106825307261202983436877818054222652207051881800620366272051782273729847531291678692629280104704178201446435493516106080507977444771653634355677409046825384442851004320185737242875497472823456615313868052293092039455678528861429472054600391718455768545193039678785941346472220146847706195855095007257447420087304179282183915227713192131711728704823400338068917197214076965426649414081117234949602343100568930823762670887510379226992794773784245703512738911137815983970468723023113503039724619543966476362712930348126497373061214411406882474380212673146627580867433099352924770061618270033910904318710968799398751698413077740953411064788430791699851405025689512574142003405910918209065903971896413505933595968603837511549599275964338222679955487365066985288447334671014258675763806734251610547852857555575314107387596430443827213840455967562552742867612964957286819612708700392382791678804495112955952772607515083395842863049185184922505978362543131289935391517585706145384552308667969778210355120900650072476529987438771507252420486547674175548987878767584862025561855836012080833139180761895964657604396698509163975221574151971898330135803716460884664895846098128781014404628944311816864561613329643661866695896936278429592424248361106477401185472385083017337753139093028547020499654338934360240113455460921248797401694290891650080989835936637687714037271136742080871064338430563233556010878790066111385399387316252801894945972661888404182961849162271600061065004877147810074131642272142111649668058876483980728978316614648701413586799166189125332463184663312085843388255403278696984775629186943088605693579172795987360908228125427982627211583483659733702038100708164172261478129813207154451269950349839414389553823715058293046021399850707480150809003940646088022789537559274647287927262639236673825566931391156718732087005016574897903912980770339468302829517740994468847489506140206308605425364714582037221112827854403977847632970251198924272377126094283207149419341552199728817200392777967307575251435271038173320212282590923539794903196202604260738027401370666253345917113485263758325628615642786604635522857920651709118976472701719390386299226985865175935339626226554405364239320131687723377799143178404196597664468081363641490605549310706898897869870162134541189616231885966784461036911365983358378313935354733242013501014667827494017373993003642016342018614701322926031962033675787194099025053556739780001794706614615530088545543699329853409940689146920593217017738376807175035408783503184533716293949145957934837594827698698884533353735562261164026436857466763178154320120939934888038363384250368) (instOfNatNat (nat_lit 2276719067156471001776159738943106825307261202983436877818054222652207051881800620366272051782273729847531291678692629280104704178201446435493516106080507977444771653634355677409046825384442851004320185737242875497472823456615313868052293092039455678528861429472054600391718455768545193039678785941346472220146847706195855095007257447420087304179282183915227713192131711728704823400338068917197214076965426649414081117234949602343100568930823762670887510379226992794773784245703512738911137815983970468723023113503039724619543966476362712930348126497373061214411406882474380212673146627580867433099352924770061618270033910904318710968799398751698413077740953411064788430791699851405025689512574142003405910918209065903971896413505933595968603837511549599275964338222679955487365066985288447334671014258675763806734251610547852857555575314107387596430443827213840455967562552742867612964957286819612708700392382791678804495112955952772607515083395842863049185184922505978362543131289935391517585706145384552308667969778210355120900650072476529987438771507252420486547674175548987878767584862025561855836012080833139180761895964657604396698509163975221574151971898330135803716460884664895846098128781014404628944311816864561613329643661866695896936278429592424248361106477401185472385083017337753139093028547020499654338934360240113455460921248797401694290891650080989835936637687714037271136742080871064338430563233556010878790066111385399387316252801894945972661888404182961849162271600061065004877147810074131642272142111649668058876483980728978316614648701413586799166189125332463184663312085843388255403278696984775629186943088605693579172795987360908228125427982627211583483659733702038100708164172261478129813207154451269950349839414389553823715058293046021399850707480150809003940646088022789537559274647287927262639236673825566931391156718732087005016574897903912980770339468302829517740994468847489506140206308605425364714582037221112827854403977847632970251198924272377126094283207149419341552199728817200392777967307575251435271038173320212282590923539794903196202604260738027401370666253345917113485263758325628615642786604635522857920651709118976472701719390386299226985865175935339626226554405364239320131687723377799143178404196597664468081363641490605549310706898897869870162134541189616231885966784461036911365983358378313935354733242013501014667827494017373993003642016342018614701322926031962033675787194099025053556739780001794706614615530088545543699329853409940689146920593217017738376807175035408783503184533716293949145957934837594827698698884533353735562261164026436857466763178154320120939934888038363384250368)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece140_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece140_q852_oai
