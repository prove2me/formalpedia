-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece345_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:09.812414+00:00
-- url     : https://prove2.me/submissions/fb1dfdfc-e518-4449-9e4d-1be1f7e1ae0b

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
private theorem piece345_q852_oai : Chunk 11475542844 11479085496 :=
  certify 0x73242665f84dccbbd8202c0ad02ded73134bb0196a1596fe4dd10f5f80e6936437294a0e34fc07c947d9b90cebb6e02706925f77df50a99040350bffc8ba4496606cb4bca7d23249e1f04062c83239c5d9e96e040014400069f2ccdd396cb902ac7fcb0174bef386d4cb12a459d9a03b1e3bc12ca772456dc701880e3e26b0624f83a4920069f9ca7d86615043e324095978ae27b3ac39de58e02596a8427fb7c5d2834701beb6bb75fa86340978a004a1a81c7f50d143331407d243456945822511e280b8c083f37b3b0dea30c011a592573d989265e805143002c53e38dfbc1020a32557dce256f77a04381500cd8a814dbbf02f8769a661796d051f8070fee2edbaa8fd5977ccd0283071c5fbb610587a01e7f38726e47bd81361cb0098e66a8102293cf7a01e531a743a8ed41dddc7020020e00030d4e50ed683d2aa758203bd6a1ac1f589493b11240422e0199cac66fe26080d7f3b7cdeac9845c8bc901b363df0f5cf796b18207cc5383034f9d8f7bec703aeb184ede73de8202638148e9e36cba2f1d3ceb1c05550ca6dd507a9dc80360fdc0adcfdb50b145028ea8b21560f20f986638060d1e5c546d3542a3c50083c4ab5b3336e8a7820029f8156a1e99f8d6430168ed81eec321b80c38a044f2adad134bb46dfc301756f5bcd545ca787a00b95efac79f7b51bf040ca67cbf6fdd63ae77e07cf7fa56769148cbb010cc1dcacbe51e87d2f92052e53da3ab9fac9eb2ecb0288d0789818154b359fe581125f0ebd381ac52ec0f80d36ab4d7709f4f78e01cf9d086157eb94e407b694be57d29de3bb18e04bff289ec9a9cc2e4038f65e13143ff3d4ca1960468221f3c119d913bf03c2a432b4a36d6a466a9201d03ca67820930349d7cb026ae95cb97019665d809143acdd135143aec0fe5f958afeb45ddc81001090001797114e85b79213d5fbb2c07969f514cef1c0275d2480439c8c949aee40fb1cc901a394d990dffaf8e015920447cde704f713ea7347240b57ed47279c6bd9a28606a28c0a850ea030e1314052799cb9229619ec78602d1ed7a61aedfc60fc300c66905509ca712c5f8102573728412cdb3230c0e26a26fb1b759f2a7e020f4a8fef58ed9a030405a085890a43803e569e48062023f58a630cb9bd01fcf23e9e4e5a9b27a0622c1ac749b65641cb6cb007a41f24e2f522f19f80690461f5088d7981ab92c057ac6b425c185df7607233ccda0c1006e907140d50988c08ce54ef760383d2fbda28e60af42724085e0a2c2971333d7603ca2c7d53b17185d77140162446f50de70d743e28067316b0ce691c427e44df4c03b7fcf3a62e9d87ea6f7e4755dd4aa2ec0800858000af175a532dd9bf710d38e0397a89bc2ebaf51ee2124083f4686c06b1a25fee39604a6ba7e0aa1d4212a3f240a33f63862d559c8734e480994e3ba5dcf3179e2e32c04a39609da8337cb8dd8e03587f8730e9c5db2cb324080086800698000f8000980002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11475542844) (instOfNatNat (nat_lit 11475542844))) (@OfNat.ofNat Nat (nat_lit 11479085496) (instOfNatNat (nat_lit 11479085496))) (@OfNat.ofNat Nat (nat_lit 5188878720879806419352162412968252899866295538427244185166953270370036928207026655589256809638293744370953250186204676250113492643026600116724057923507320797917248301125627238153445577639050487603869228964645736975821806008954229091925896134771076002467367702638384353480537346878156757866515153857496426153209946436334764992759717468949989891740656178574265739759368743231169672951249505687642970988406105299931018354585047092589502783597173222184475839582010262369696219376679910494129786858393802016398138461398940255659851420486008596987491011643679910049383182957572632010891306280695769517621092978026787728705801985954294318849263617927284359819529514456035150622069579237135572342894200543870290716873635286600779352935030967710435133734490964417802797837719612193499405031101477282475074158034609233092342073140076524699133645554043348071512953282932301601748835141268025059981354337268993701564949769103432097415957018445896727583066448073628971633406351626054383746958599880737322321245206820158553227936971389962628610104456238496489928036187117995128597719699353777230580001766088009251956785153372947037079326658346098870506014946356371225594192621319661244124441712387228932228047805722076070872872513341836345154321279493352063379918587341681693633543195294049595038790604038021511043319322371078760189096852871977985425000137911840520625471173862639201706322836194185311574163715262257151969388487570854411399443949726232584316112018047865253526690438379440070885378672569678519812575601757904759000000495862703095378534743902907145112491850549795910923826553844022016742984829500207615348794672903416511293716219497904769478212344405886417408115237905536379997511273002374610567139503860481125708391482523830384305355042281077644032692660664232569955960416172240973702444936977465549821590208566992255137307764360094741528315335988558850324370004038891660306504768895417708901678505551548163015789946621479484725719349026932266814049002856501239010269643481179051073920438543176585485106647038731415810327991491467350763604755563755301263854782466071508454393510008740588482028986790792813706016586461348342633818658676331913721136434073325536490958748491454959819326171767956748612473064827341271967105698373885535147673891462698252615515955751876061569708162548882484195695080740387728412263143473447522492471496083525452940208607063449885698204165990132366444665957813372590801172926673132330262178022718427419216753543904673676293651777973955367348912589893796146727339422285817964683104119559720646258266534693399090060106349032342963195963816787502058220170213064706) (instOfNatNat (nat_lit 5188878720879806419352162412968252899866295538427244185166953270370036928207026655589256809638293744370953250186204676250113492643026600116724057923507320797917248301125627238153445577639050487603869228964645736975821806008954229091925896134771076002467367702638384353480537346878156757866515153857496426153209946436334764992759717468949989891740656178574265739759368743231169672951249505687642970988406105299931018354585047092589502783597173222184475839582010262369696219376679910494129786858393802016398138461398940255659851420486008596987491011643679910049383182957572632010891306280695769517621092978026787728705801985954294318849263617927284359819529514456035150622069579237135572342894200543870290716873635286600779352935030967710435133734490964417802797837719612193499405031101477282475074158034609233092342073140076524699133645554043348071512953282932301601748835141268025059981354337268993701564949769103432097415957018445896727583066448073628971633406351626054383746958599880737322321245206820158553227936971389962628610104456238496489928036187117995128597719699353777230580001766088009251956785153372947037079326658346098870506014946356371225594192621319661244124441712387228932228047805722076070872872513341836345154321279493352063379918587341681693633543195294049595038790604038021511043319322371078760189096852871977985425000137911840520625471173862639201706322836194185311574163715262257151969388487570854411399443949726232584316112018047865253526690438379440070885378672569678519812575601757904759000000495862703095378534743902907145112491850549795910923826553844022016742984829500207615348794672903416511293716219497904769478212344405886417408115237905536379997511273002374610567139503860481125708391482523830384305355042281077644032692660664232569955960416172240973702444936977465549821590208566992255137307764360094741528315335988558850324370004038891660306504768895417708901678505551548163015789946621479484725719349026932266814049002856501239010269643481179051073920438543176585485106647038731415810327991491467350763604755563755301263854782466071508454393510008740588482028986790792813706016586461348342633818658676331913721136434073325536490958748491454959819326171767956748612473064827341271967105698373885535147673891462698252615515955751876061569708162548882484195695080740387728412263143473447522492471496083525452940208607063449885698204165990132366444665957813372590801172926673132330262178022718427419216753543904673676293651777973955367348912589893796146727339422285817964683104119559720646258266534693399090060106349032342963195963816787502058220170213064706)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece345_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece345_q852_oai
