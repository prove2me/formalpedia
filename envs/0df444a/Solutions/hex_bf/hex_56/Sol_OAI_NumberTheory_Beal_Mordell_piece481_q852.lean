-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece481_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:07.896845+00:00
-- url     : https://prove2.me/submissions/c626c262-1b69-4cd4-8829-90cdcc873bf8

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
private theorem piece481_q852_oai : Chunk 19422462228 19429962772 :=
  certify 0xc000e4000bc72f4ee92769188cb7d4b00dccc736e46eddd935d92010d281ce95f888baa452403507b9c381ef9f8a7e03bcab991ba1095a9fe724003e061f879ddd3e0a8603bca1fb83d90bdb064300dd81c6f144691d1a6180ce6b68b4d9baec4850c0d467612697c6622651496019e63cfbc2ef4d0dd2c70136c6984cf199c6a7a06cda14f5000d4d4cf40dfc70a74697287a7607c9e5dddf1fdbc6fa7140c581208f27ef01dc804e4609197de6f580445004cf4c9ad00dd99c8a180a0c0506011c3e30d61354b18c4e34154048e83085277c35dc7b000c10002b1cc8c15365260ac86b32c03e0c05b95a4a64cf4239600ff285c88893c917cec70128cb27c73257361daf92022eb35662fdcb2b5ebc700a3f43def63c803e8d8a061f0eb74002bc8705f1403d5e9c9ef41b78f0f86065822887ec63ccb6bf01b8932cbd8f50c5ece1814b14679e9649fcb900cb98e706eb8e2619e9e243b202e709a914791566bafa1f9517feccd5780f6a92ceeda6dbb6b3dc900c855351ca7286e9b8201c490caae155458e54792e76407b286f2919266d6de1f1edd55569ca9e95852401139c627db19c16e04002fc00095612da95844c376418c700e11b4375c07542ee26381f165dc83b8a7cd7750c0261ecf3cda6de602a0807cce1ec845b6f9b730c04afa3a203878e55bfa280317aedec4295d203d010003bde41f87f9b800bba2c6771afaa20df32c0319ae9432108ef13e080c3e8db09ae13961b4100871502a2b5a1eb67fe5a781a11a3b94087cbb88005d8001081a644974f0d2eb26786680fc73887c5ffd29dacd49026caf2d9c125b30e7df9202d48501d5d321952464700a33f713282bf6f93618052931b0e116b2db900389138bf3862257201b49d817b889d0143e7d4f00ebe054373f74bb932180dd5955ea9bc99b238f4900b07a3d0db781b4a1f806670e86469739bf832abd100e4b5b30011e0969d3988d3f5070c99bc84b240df4404e089cefda5a08046c1811704f62b547ba1b9d9005d925e77ec2605b7a372c0bbdd35818a43fb2c038a52a9c3da25867000b70001c35df43c599f337da1172c0d55a14e9ae19b3c610e9601a35c3a900876d66bec7006e7d4b893c949a2f16381854d828ab334affe334901d6ff6e36942bfaccbf9203b72bbfdfffc65800d140ecf53abbeddcbc69a86000e073f12af91f0d8b4700e3d56d8c0b7766a078ed1d5792c66bff071403452aad1a9c7455b3e280e22789a1628a3b37945019c24a82617d435b9f80e3ba21cfd2ce0c5a50c0e7e26d4ffbf3a8697e03b56871d92c5584c24f334034d2a4c3c505de63208070955b64b9d04baed352c0bd4583f828cd29a81c154e7e6cf3888993b1c0317f5bd329b799a9e81138c4dadccec92cec080059800218000d8000680005800038000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19422462228) (instOfNatNat (nat_lit 19422462228))) (@OfNat.ofNat Nat (nat_lit 19429962772) (instOfNatNat (nat_lit 19429962772))) (@OfNat.ofNat Nat (nat_lit 11904571508634010457984832737333454279879582981228984150526527377917329382917686865414741427799203621692374307526897382349899612383295424244871175437106108174531880555174425813291634129113281384071245676634365874699384509568805207137338312392917078897554797083280575948441915900013095403205803806073453684931366694787968587914281327308207078497733130225180813061155709404489468432728572523001748422884129898815373321660282091575933028581719890633628965518584496929020191168805090568165768693117929455768216715884576544594300991326336167775562081037791009067611442925416778057297622746902393070150710351676334547124138926891821368101563481449956717558346526634872131791624697754328464873803905605546717460228972133769023029224599743525062297375426805743805624294159119753571711888310790934218365343383030280947874453068894706817135488552636914797037584070174889950555946750289404775384841241645315576789477200142503889010565002353285574404483242371743964251656524825344181900839113886518081933883342389736641764472776215690815500092225035244680162960058973542061745635290698198586348052074438210429788702897557849332925919281226565139199165390726926211818761559668997309599936685536418415473721304301637804582497463079609779149276881381382125234608036247003347612782792705063760415772379178231495195128764965828877265940372981614928603967238846683123088417383338225485316495750192335119425065271424849217280069609145989986466461384229938848197491595640496384685372320344470548987610191308370996596948530825759825068359758497386808919025120815648556128977933606278876080821803505485833436278887155709719029671031031074242265834825826407894124424850043938611466539474494158144739913892763105966392671441937094931555904825144922403843969386003380976547026620968821489177757644338038848141929848689151186095094050844775893438322432362975418656896393193512236301816937848110857296126576546490126570807840899560138387364873229149202528723822224527834449250056879184090461327015246815702069419456530895959262966586019747986565012495444076970116037886161670527743762589888236122318972221669953554153549988457748638034090831501570077289454001795368384395439764241991077109903424514862648839044998389966196365464282641319363718497169619819503951979096222114196226189162969074522878373927569483850369570776809670296298594014366918123976288132892129974372944378491826786222703085562223091401560543901004721051999575919693664701777235398520002367060249356377764915576836) (instOfNatNat (nat_lit 11904571508634010457984832737333454279879582981228984150526527377917329382917686865414741427799203621692374307526897382349899612383295424244871175437106108174531880555174425813291634129113281384071245676634365874699384509568805207137338312392917078897554797083280575948441915900013095403205803806073453684931366694787968587914281327308207078497733130225180813061155709404489468432728572523001748422884129898815373321660282091575933028581719890633628965518584496929020191168805090568165768693117929455768216715884576544594300991326336167775562081037791009067611442925416778057297622746902393070150710351676334547124138926891821368101563481449956717558346526634872131791624697754328464873803905605546717460228972133769023029224599743525062297375426805743805624294159119753571711888310790934218365343383030280947874453068894706817135488552636914797037584070174889950555946750289404775384841241645315576789477200142503889010565002353285574404483242371743964251656524825344181900839113886518081933883342389736641764472776215690815500092225035244680162960058973542061745635290698198586348052074438210429788702897557849332925919281226565139199165390726926211818761559668997309599936685536418415473721304301637804582497463079609779149276881381382125234608036247003347612782792705063760415772379178231495195128764965828877265940372981614928603967238846683123088417383338225485316495750192335119425065271424849217280069609145989986466461384229938848197491595640496384685372320344470548987610191308370996596948530825759825068359758497386808919025120815648556128977933606278876080821803505485833436278887155709719029671031031074242265834825826407894124424850043938611466539474494158144739913892763105966392671441937094931555904825144922403843969386003380976547026620968821489177757644338038848141929848689151186095094050844775893438322432362975418656896393193512236301816937848110857296126576546490126570807840899560138387364873229149202528723822224527834449250056879184090461327015246815702069419456530895959262966586019747986565012495444076970116037886161670527743762589888236122318972221669953554153549988457748638034090831501570077289454001795368384395439764241991077109903424514862648839044998389966196365464282641319363718497169619819503951979096222114196226189162969074522878373927569483850369570776809670296298594014366918123976288132892129974372944378491826786222703085562223091401560543901004721051999575919693664701777235398520002367060249356377764915576836)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece481_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece481_q852_oai
