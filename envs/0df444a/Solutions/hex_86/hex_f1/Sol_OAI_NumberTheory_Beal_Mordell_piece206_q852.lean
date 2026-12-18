-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece206_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:51.67461+00:00
-- url     : https://prove2.me/submissions/146844d6-d7b7-4366-bb1b-a3848dda714e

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
private theorem piece206_q852_oai : Chunk 7542667012 7544441568 :=
  certify 0x198d937ebebabedd2b7596054be43b7deedd11adec7024a5652313bac5c2c529206f77535a763b33aa95140b16ccc2e358425b3780e68109d51e3d16393c4152c4d023c8670dcbc6052626669a0460aaf433d41232f61140698e1a6276b9ad6d1d69602c49bc4bd56c6aa03c5cb027679c531644e8812023813ed45fc7bc6efae0410200446003f676e33c8dd475b8abfdb9a0591e3841dc9bcbc61f14033479da277beeb1e6e2817316a4de4edc71d37e0cd027ba0e4ea61f77f10e638170f1d0de9f501823f7490373b52efb9c7eec02b6381003010021bceb599c410e4a012f949031128841dfcdee8d7909204c886aea174032ceda12cf023a6b523d7a6a3c9d8119cf5b1b6d3b22b1c092c0487546c12daa21cd44a4812ba8998eaead9cae0ba4d02888791e23a0502897d92055b9a6324756c611f2d240b9a419e6d7f282aa13c9606b65906b92f9f1d6d9c70313460fa1ea39170608a04e38e444da985c112d1409f7231898ef60ce77b8e0505cbad5a5323b810bc701d0dcd739e7dcbf37da381529619c4c816566190c097cf2346ebe16eed68604efd8330b70d98d758c7024722c599cad157bc68a05be5f1dceaa8c06abf14083094ecb2224cec478604e55c8c5eeff01e93f02aa4f0e2bfbf9f7648204c66c5dd385d4d56b040e07503c19ca16e15e8136cc6babde17a8a44904d02c3d12e7e70fa4c1d815b643bc7aa0c0964fc01ba0fc6303058adc813859f00257816fafc7f4d02775c794795de666aa1814bb0dc65d93554fc90c0c471acd1941536bf20815f8907f2f23a9a6370c0bba1ca0a3b065a4922281a395c708e8dacbe3d0c0b482c452af280152f58e05881cc9c9c57ef6f0f470278d9c58ccd8ad53c08a04718ca65e6401ea587b240e15c72743f4fec2fc68e059d554aa8ee13e353e4702774babca582f740702a581c2ca535ef057eca2af1c09daaba7f306842bbde2800101d9a7c2d0acda50c0c2364710177444f7a48e04e39700be1a7466a93ccb02534a151dac55c3568be581803f71c3f3da1111c4502927462888cdfc3ccce69a02beaac89dad435e0ed7240a36303d3e398984cca4a681337fb431b46714e7091c047db47f7ff43ac71aa64815cb12f6e3f6118aeaf92c0130cdf543dc733ef1228128f6811affa7f078cd1c0bc7d215df5a8f4b7cb06680992826cc089313fcbdc9020062e00476abf2e718bf0152e186920566e79f4f1f163136b013408fb8524c5377e8826459604f286c8712957f96f8af340c6d3b197cb6bb643cf8e04c9fb9fcd7203850f9ecb02a622d0e352b8804aff9204fc57dc45619e0181bd240a16a5b921c09278a018e04092c93db9d9a1c4a430289634a19fb260c707797a203e44ce249f990556bd44b02fedf4969f7d316ea21813c8a1edc92aecf99331c0a0518fd3f4cec32c72280db496827bbc21ed2c1027815320c72811a79a992051c1511256f6a8bcf6124080197801477ffdc7ffd7800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7542667012) (instOfNatNat (nat_lit 7542667012))) (@OfNat.ofNat Nat (nat_lit 7544441568) (instOfNatNat (nat_lit 7544441568))) (@OfNat.ofNat Nat (nat_lit 19319908254886807900252392277339872758830048875871632932036206394228411491299150186427757568564006731511323222967523893131665453266451843056393673722140538437262470944262038865090325528302196099672483126085589970082192144859066619967710815763015206012495843385946570377258203806066539604932963272110708838038397505288328698323650851881855431586869698466328065595659614627849135828480029539990746940965222730067535581543041552484507918447396945956371245635208102444573755988462979857028093991652921911994275906793533342380674490514558624114146647136238828145704823812644144004902092862101387067619843132365638024122882841088574582083019306245387735154403164268000219152465099235329602041943530042030180705578045877455461033207094891443855796826519384901393110167201188656240365770814035030679282987073551883770823475196216760911072695931883179193768640005155834694949687918885306416256541841136225650506608665512335077746881986653450444870967492538937663257060026543290841068466107126376724389628579121387541671912382580385292122209930331756792919644801766072548934233142372181202411460417370859461339185279176204740087670249530994303561165817492112904857304677198832381356700239002417937081583535753500754229253490890008159436013487309669710671538309806417444997816187016016853621042478515811692837222615797763622677859188118730668647886272902451545721594997456591115406151783140278204496320847555928988241361405755750728721263084673646790390462898363032091664461254418991922473863653987465064320842337450652978053670545502224310957713153784123297555089035061267433749792571918268012610967832542103367431819683611713852320501905051547768198688353570310322873605250148514463137082325917178235465832213262400810527196780808745122093893688272609430506756649798526260716186972908599760139154412744721521476018828318144007026443475135798184995620446435174891253613668923356785758482466861991913999155843977171151812176485603438552198373008299015902701097487512406088310137897518494098426363609367318598055035024372031479545322462687388528119824180993136258451840098320131456261812145874992103828344261542397195395857742036388516505863735358132501296299938563586521866810309114646336284451581357156002094694330712606165252577713958515923417585631609320865393005452798488464697234579569613035836879772778151867308324244596251592100829322221171205621609217566299299742647694575456069142033554862158615758858814442937319217393348407500876441496531150027352096613309120784029571302433220944823631558755438861638144072333302019896143552439898565189493664469735881145931439353321439923937980126331540086456321) (instOfNatNat (nat_lit 19319908254886807900252392277339872758830048875871632932036206394228411491299150186427757568564006731511323222967523893131665453266451843056393673722140538437262470944262038865090325528302196099672483126085589970082192144859066619967710815763015206012495843385946570377258203806066539604932963272110708838038397505288328698323650851881855431586869698466328065595659614627849135828480029539990746940965222730067535581543041552484507918447396945956371245635208102444573755988462979857028093991652921911994275906793533342380674490514558624114146647136238828145704823812644144004902092862101387067619843132365638024122882841088574582083019306245387735154403164268000219152465099235329602041943530042030180705578045877455461033207094891443855796826519384901393110167201188656240365770814035030679282987073551883770823475196216760911072695931883179193768640005155834694949687918885306416256541841136225650506608665512335077746881986653450444870967492538937663257060026543290841068466107126376724389628579121387541671912382580385292122209930331756792919644801766072548934233142372181202411460417370859461339185279176204740087670249530994303561165817492112904857304677198832381356700239002417937081583535753500754229253490890008159436013487309669710671538309806417444997816187016016853621042478515811692837222615797763622677859188118730668647886272902451545721594997456591115406151783140278204496320847555928988241361405755750728721263084673646790390462898363032091664461254418991922473863653987465064320842337450652978053670545502224310957713153784123297555089035061267433749792571918268012610967832542103367431819683611713852320501905051547768198688353570310322873605250148514463137082325917178235465832213262400810527196780808745122093893688272609430506756649798526260716186972908599760139154412744721521476018828318144007026443475135798184995620446435174891253613668923356785758482466861991913999155843977171151812176485603438552198373008299015902701097487512406088310137897518494098426363609367318598055035024372031479545322462687388528119824180993136258451840098320131456261812145874992103828344261542397195395857742036388516505863735358132501296299938563586521866810309114646336284451581357156002094694330712606165252577713958515923417585631609320865393005452798488464697234579569613035836879772778151867308324244596251592100829322221171205621609217566299299742647694575456069142033554862158615758858814442937319217393348407500876441496531150027352096613309120784029571302433220944823631558755438861638144072333302019896143552439898565189493664469735881145931439353321439923937980126331540086456321)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece206_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece206_q852_oai
