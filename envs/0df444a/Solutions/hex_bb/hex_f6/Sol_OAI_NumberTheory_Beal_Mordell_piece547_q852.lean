-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece547_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:13.297636+00:00
-- url     : https://prove2.me/submissions/6f9a7e7c-87dd-4e47-adf1-5c72d5470623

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
private theorem piece547_q852_oai : Chunk 26318853604 26333568941 :=
  certify 0x12ae64c845f751a65e8100016fffff0006cffffe8e510d266d9fead12ab2c0c815eab550c97a199e39601d0df45de81e94de73c7000db16b1e4c3847bae181c0893ba329c01bc44102f88b60f9d37ac89d81d750b23d58c6cbeec0104dcf38285149cdca2806cf0cc6541bc94a30750d805d02f01985f04affec71f8c51a29a044e9ebbb00e4349cc4a0c1f622af959ab81d4dd98d9a8ec9b4ea000d9fffff30f124fd130b9edfefa58133c65821e3fe9cc9c45004290200bf7ae40a7a0006aa057b34da432ec303590e41295da95927a1807675313112ecb4074102000ddffffcc9ae5dd2774897f2749200f68731862ad47c11a7240f76c976e59a6b27f2f8e048d60f5f3e992ee3704079fe402082e764517e060e9bdf6c7361c7fb040ef6dad2fc12a90f4d1e48019367803d1b5ff0a444737d900a41a7ff2f8e8d09d7fc08eefb68527bdacf8c90387b606728e8205d38201f57eacc76de56a12d3525cdb0361e1d312b9f7997ce3737b68a11a7faf9e033c01152be023c77dad818601df9ea4f6931e766ccf8ad54067469e13a1055b4001bbffffe6e6d6e66e1bd059521cb032c65ca0477ea8a78d6a5817e04da43fbd9c423b4501e7e50922b02fc3109f9202e28c5333db9061bc0c700dac3b171846626e968a01ededaf676dd972415140928060d2680945a81396874b7d28d99d1b0c0145952e260332db9e80e3f2203fae8f53f3d03a484f59ab2ed83f7a02830067439b3bff6be0ef63fbeeb205056b16f8dcb2136fb2ecc65b432a712c9f81b965ada41113310012e192902bc662fb6e9206e596b690444cc3c4b6d77e8318ba80356281f3f596b4bb94bc3900a71fa64ce69c90a261cfcaa00ae498c712222ee5b4694a2d9dbf84fee1818f905d206e9399b900e81b4ef5e8ddbc27d929a0535ab90c19aaabe000ddffffccae9b137e6586bc78d65818a52bac063cc238bd03c044437935ff75b8002d729680aa78b6a86b53c02cff040963f415a7900070ffffe781b0adad866722800d2c017c8b79b7ae0a9f31ba480fcc4df4e6000bdd3f45030b8881f96d4917ed38a03f3719f1994c90993514017b71cbd1488b5949b8e035998dd9b891408cd430321a9a0028109898568a068b952abb018dce17040798f7399bb722e8a7e06a916ce506cfe5b17040f1b845e923e0d5867e03f9654c59df16afecfc703667405284b1990544a381a3ca3959e9432e2edc500d5946efc14aac7f598d7eaa06175859c35a98c4e3e6a24871567e6cd995dd960086ed6c6f7577ca3e3f783540168cd1721089486dda83014180a0c080038800098000980000800017ffff8000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26318853604) (instOfNatNat (nat_lit 26318853604))) (@OfNat.ofNat Nat (nat_lit 26333568941) (instOfNatNat (nat_lit 26333568941))) (@OfNat.ofNat Nat (nat_lit 371032634417486786045238418934047098781266436443625017534689589386565421468690065824110666520508473544910208409324112344651905780454622488838299913150754192810607344580167079966089252419047582523539059344265175683091765701814068129245262364060615080558868586504325598701023177624983156459265796987281518546559255652791539291038824420815144593348069429769721549046195134347279649293166465630854182757313221564141313599436099308860196632150181205142669411161691664537757875035524191618466529452481378061015481523563899521501059287637908739209403638205573033643616347651241373329003406829893592963339808326435097572861848635790804579939949423230808266801421389421376386034514907130630919193176755989520469114450035404386632568041844427033573010460585054771129364928515121706386657869243652828506918170231984646364816162075976345039569579791154177720365613960523260629695191395183223694486611463291504913172464415813098423710797828382963399843380404452322160831930338608015267798306385100761269757763507087387909069203990701999106024673407347563620315830472612150188370930506663067672127532783882319216195001869855737746348329633602575525528107481889308866735002369926162513102096756120400509720799448940636004079513612703813479173628023116008625576385663916405153308578059400339941383534886044077020813830811226399456127347535759063055274109125946617118906354506443179772939628682610993299152560080276174305002860994856266775543264175850791997941104826608699340279600122589993462896568691174446676567323146307853985655107224236363102806632130396286254649848805667361955308218199759090966340438684399773752973990759217000949013563159998988150392258148933250640088740899026064894927301352392714004165622868978818303102006505822694443403144292778810324536373464175506981340543203131559781865474716196485499682927635211655784360180747513421516603807322145930194489014496250889449827329195356956831870078377848493211040199609311364696176084212073171166903586030220480675230701238904554223341815779428841850438495034263069030576864952614566113384996007766344092228913686807284350677827246522644028914035792866189587482705542972441303137257108612234921723217343806757509014417666276358458482491459429412980774039148787821654146193339187248707249471547753385428465775869204440155937748149189214309650622488716251998191622) (instOfNatNat (nat_lit 371032634417486786045238418934047098781266436443625017534689589386565421468690065824110666520508473544910208409324112344651905780454622488838299913150754192810607344580167079966089252419047582523539059344265175683091765701814068129245262364060615080558868586504325598701023177624983156459265796987281518546559255652791539291038824420815144593348069429769721549046195134347279649293166465630854182757313221564141313599436099308860196632150181205142669411161691664537757875035524191618466529452481378061015481523563899521501059287637908739209403638205573033643616347651241373329003406829893592963339808326435097572861848635790804579939949423230808266801421389421376386034514907130630919193176755989520469114450035404386632568041844427033573010460585054771129364928515121706386657869243652828506918170231984646364816162075976345039569579791154177720365613960523260629695191395183223694486611463291504913172464415813098423710797828382963399843380404452322160831930338608015267798306385100761269757763507087387909069203990701999106024673407347563620315830472612150188370930506663067672127532783882319216195001869855737746348329633602575525528107481889308866735002369926162513102096756120400509720799448940636004079513612703813479173628023116008625576385663916405153308578059400339941383534886044077020813830811226399456127347535759063055274109125946617118906354506443179772939628682610993299152560080276174305002860994856266775543264175850791997941104826608699340279600122589993462896568691174446676567323146307853985655107224236363102806632130396286254649848805667361955308218199759090966340438684399773752973990759217000949013563159998988150392258148933250640088740899026064894927301352392714004165622868978818303102006505822694443403144292778810324536373464175506981340543203131559781865474716196485499682927635211655784360180747513421516603807322145930194489014496250889449827329195356956831870078377848493211040199609311364696176084212073171166903586030220480675230701238904554223341815779428841850438495034263069030576864952614566113384996007766344092228913686807284350677827246522644028914035792866189587482705542972441303137257108612234921723217343806757509014417666276358458482491459429412980774039148787821654146193339187248707249471547753385428465775869204440155937748149189214309650622488716251998191622)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece547_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece547_q852_oai
