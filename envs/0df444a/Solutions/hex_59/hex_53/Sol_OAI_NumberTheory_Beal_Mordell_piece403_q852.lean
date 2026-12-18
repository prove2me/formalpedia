-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece403_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:27.24787+00:00
-- url     : https://prove2.me/submissions/186ead8e-b564-4e69-844f-8141c2e6ad2b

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
private theorem piece403_q852_oai : Chunk 15229725913 15235743768 :=
  certify 0x17385e88ac98af1e1bf8e0461445681218c7494ab2408c79f2d77cd38513f724806e39fca131953cb1751c0e3ce184af3285940822817388415f2364fe2f1c500e175990d31a3cc07e638075171a2a12ab374870c0cdf54a3c80a567de56280490d8a149ebcfbe4b0c03590a1bb4b44694b6b8e0694a813a91ccdc93051404c9d28657277ffefe6280578e3edd894bab7d6f1c0ec1228730b896cae786073e93534c1e7bc8d0f140b14bd3fae50a205eb86044c2e811ab490daa97140800398000b8005a8000b32fba7d47256b4459c0a680666dd2ff264d04456972c0053ab036f3bf43447bb96077a3d162ec803753823cb033012c1c66e18a92ef8a0535b825301140ed7e59cb03081d7c6cc63a20bf2fe580d2e39c49dfcee318a0c900e9d76a9d157ee1a646381c522f59fc440f577471c0a84bf41390f35984ee280831c004afa92bcc70c4901076d3bf7ef617cb52a38084219fd8ee7fa43287c9004a005740ac829b2f8206373e5ccbf3093112447008b219cff046d81304e380926c3a4391494ab7471c07d325d979af6ca47458e06728e44acb016f0a5ac701c05d4b326db9c0fdf8198e89c06342f505f70c04be1e3cdfbb35b9ff6280dd923c80ec5f0e5250c063b320527f3e5448be28019dacee8f67a2c7e645007d448390418c0475f818be15742307eeb50b0c05e679a04f9776184d2280a0c03e0ea3099135d41b7e280a8a197b4edaabee250c0cffda8c885c0e94656280c6de3d42209d6e0cdc502226a0279d7328fdd809aa6bab774b33f5afc0a4b59a4df75f6c8378607ab33234857b9ee7ac303330304f48e437cdc61810546d3964fb55f37f0c038d0562d15ef2d7760045dfce51b29416f3040683785bcf8990ec02860394fb75593f97a513c300cff3a7292f5ceb7982017ed3ab34f3c5c977c302d8bb63c79ab406b48204002ec00054002fc000496acfeb908b03813e2acb034fc3ea223d83b3bfd8a077026eb8e2c166aea43012630b0359827805c03a580cad09a794ba0d2e340c9025efcef5f92a8d2a9d39203b63b67c1622353059d2405b7068d61d22a2ad6a8e02315a3a04f4fc9f5eb140b94d0b573615fea8b8600ae9f27ea187a0723f016a4d3074cc1d4da5e180f908cc7a6da078c730c03784e0971ccfead5b86038f8565b62d0620b7040d15749319cd1c5bd60815896c6048e647572c103664def85ddbecc15846580dc40ed8c9152dab3c103f15013fb977e5ad7a030c17d14dc977fd4347734080061800088006280043800118000a80002800008000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15229725913) (instOfNatNat (nat_lit 15229725913))) (@OfNat.ofNat Nat (nat_lit 15235743768) (instOfNatNat (nat_lit 15235743768))) (@OfNat.ofNat Nat (nat_lit 261019893024680700341383766355851364128810414912892165149833439957503166396588413163988584633507264796853498196376525241943127508371106565363839952440723141538418022083672207551936249071656263377523376412215867354238843616067073716830025843080249983263254838130788996853298970580442238777448896392374855669030228252036205983264631010067249175223341540914779638666607513449298657513110560938932042917466004323484777280310993808134590846730294074654958798633327417242252193367285425751417411496224056352121878969930475378933343020062803667117989322462637903151296783693598470539555300810400376177113184762525794571775869341076347406922244166567428608834853032032654190433277796685528872836157546748007934095837152760432241678203781068228929671708015713330664342777643836221618505665670510619481118641095820804072894172012589014581854886914921729087578909002163339231151888848266452178443149730687381896392352512775693714617073912778774800380622026668844160287359275419534090180732266311145738844720275329396693626481039274876772180506424794136406866923880718731462370243550554226793511218287076069728882097657212357595697642331508483274960311586671641518450698580432006041382968478377317719519247222185508345393678190580057214388068968988865395594979977710917443421679922198849888420110309996742667650560319005769831639749592750219122971017412771181067807579298410898013480150477094374302047276386756101006873378047757955749206621648909953471839164777122729225424656985148906593884724333061314166275553479136962555441255555395099390417112414390616590931401698761919770346034380844692594602726357834441317203902230929292787688921137161203218883398782963562720621008463437460126099693952234319686088230947473042373762631467751899040795108438724229862904085352515039582221900274153527865990443445292580210949339525469677750306521201663358377618695713391258996608420326920051776491988778542837629607559808323932955056764848964022025106334171713030234281160411758763911140833223412291863001715461255170063658870685462264771547399826113173013364076303402819873389997424514569427152805733511617489929086133783991306271335177668263346150241413548338543926272863397679309422532105918868294250005427222327190912180136828713191007971397934727470514179) (instOfNatNat (nat_lit 261019893024680700341383766355851364128810414912892165149833439957503166396588413163988584633507264796853498196376525241943127508371106565363839952440723141538418022083672207551936249071656263377523376412215867354238843616067073716830025843080249983263254838130788996853298970580442238777448896392374855669030228252036205983264631010067249175223341540914779638666607513449298657513110560938932042917466004323484777280310993808134590846730294074654958798633327417242252193367285425751417411496224056352121878969930475378933343020062803667117989322462637903151296783693598470539555300810400376177113184762525794571775869341076347406922244166567428608834853032032654190433277796685528872836157546748007934095837152760432241678203781068228929671708015713330664342777643836221618505665670510619481118641095820804072894172012589014581854886914921729087578909002163339231151888848266452178443149730687381896392352512775693714617073912778774800380622026668844160287359275419534090180732266311145738844720275329396693626481039274876772180506424794136406866923880718731462370243550554226793511218287076069728882097657212357595697642331508483274960311586671641518450698580432006041382968478377317719519247222185508345393678190580057214388068968988865395594979977710917443421679922198849888420110309996742667650560319005769831639749592750219122971017412771181067807579298410898013480150477094374302047276386756101006873378047757955749206621648909953471839164777122729225424656985148906593884724333061314166275553479136962555441255555395099390417112414390616590931401698761919770346034380844692594602726357834441317203902230929292787688921137161203218883398782963562720621008463437460126099693952234319686088230947473042373762631467751899040795108438724229862904085352515039582221900274153527865990443445292580210949339525469677750306521201663358377618695713391258996608420326920051776491988778542837629607559808323932955056764848964022025106334171713030234281160411758763911140833223412291863001715461255170063658870685462264771547399826113173013364076303402819873389997424514569427152805733511617489929086133783991306271335177668263346150241413548338543926272863397679309422532105918868294250005427222327190912180136828713191007971397934727470514179)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece403_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece403_q852_oai
