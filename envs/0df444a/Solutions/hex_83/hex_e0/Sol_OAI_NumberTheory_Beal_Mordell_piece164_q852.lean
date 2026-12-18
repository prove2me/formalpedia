-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece164_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:01.773152+00:00
-- url     : https://prove2.me/submissions/a973c1dc-6b10-4a44-b04d-02104379dfd2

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
private theorem piece164_q852_oai : Chunk 3816160744 3816448816 :=
  certify 0x6a8826dd2def8ca04ebda781b873b151f1b77a4b43490370e762a3e36ef496869206e1cec547c6dde92d0d240425f87b6b3e97cfe0a280758dcd25c01494dc03ac6e692e00a4a6e01d63734970052537010958ac23ed32278c8aa44ab201d63734970052536f4b368afc70ce1eb454702aaa01d63734970052536dcb8fd00645702360d8d0a78187c45a4383c2534ccb8fd00645702360d8d0a7818268a9862e6530c478e24828f32647cda8a00c6ae937c926c078e24828f32647cda8a00c6ae937c926b878e24828f32647cda8a00c6ae937c926a10591461593760550a1816f10e27572494bb5bdee1bf282c5ea1806935af91c910feef69948e356dd8305bab806b95319d7644e1cebb349ad7c8e406ef070f32d56a5bbec52c041f56992204a5d97f1c92c61c3778387996ab52ddf6296020fab4c910252ebca17a88b324aed8738bd53d6047f4900ad6238ec5a51569399c5173a01fcd1a4da51da7e00aa3f6d1a8b7a61899e2d065f9f54fe0cf403a46d21c9049bd30c4e00031ffffdc968b9441d80950198a9a05919e2fe3fd0a0a843f4b01ae4ad0663989529e172581076a5825c6b11f3c3bb4d01846c4de3f2c6d2607092056ad25f89b6eb4996f8cb026d3014365fa2900b34a580f5b3afdcfe452456fcc902b97c8e253aefff3e1e9203a13eaf70940dd58914cb03b33e690debe37c8c4638064cd24e090ab3ff5e71c05977ce37acba2bf7db248105dff4a7ef499257aac902bdaa96a1eef0e79a623816d66271673c4ca3b5c502206dc165eaff26f72a3810aba78b15ce3ce04531c007e6f59eb56eb96818603d052874fc2131ad1b1407b975f47315b3b8fbe2810e59eb61f3ca9f6af71c0a63f3692e90aed19208065d00f63f299df71c102585728d3f4bd7f308203d53e9a9f1d39f7e7c3025c60870cccdbc913618113944f78eed371ceb0c069f82168663e9c016080cc127ffa570931b108bf3c02433479f8ca8159c80de0dd5169f2187d3d57f3c0f349e55091dadbef53e480c7e8f24f9d4f89e4fc077afa58fff9945507364810c8b9838b26473294f7cd01e0ac093e8c28e185f81f647eda99cf8af5673c90176adb11ee07613a5f818e9998bb7a2ec87aa1490268e18ab07c32c3e5a72580bf7d65da1fe04346cfc9010498cebfa3e18c87a07d3a147960c419de1dc7016c9135095de90f5d81f34d2d8b719be047ff1c071b85480854440b85de480d33674d32e93134bd000fb278e6d2a3aa25c8a0387e78aebe7eac3e98d240c1a7e6da66a84357605c49ee2c6c0197b590407e06c55b012dae49e812b5d5d4511198c23a31c0801828006d800007fffd800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3816160744) (instOfNatNat (nat_lit 3816160744))) (@OfNat.ofNat Nat (nat_lit 3816448816) (instOfNatNat (nat_lit 3816448816))) (@OfNat.ofNat Nat (nat_lit 2557913446735254334717041926210241654339161487604484811336317369242679128595673148644316608084097499592784865073879802418948424204042189724276046648283837780655591569927798558860927518638137222383652864943285876790419037455509010932100596954511233991139120962940370175305293590183902624800056671718401145389692861145798713585204785935901918528838034986088917329308501245261757909705016122267591419263947074791755708345886870596747655667926557678810500788493024498320633588901051428007597569123713436220614350215896417082990905896946775559373342359256599101869387180549959539491059936252760716117414435421278915462325601604152316268330709149991572796493413102273866818150761583065667082726795669724330821617123438304758784273065005564768426471850827994320972779655357658359380426017070040522572993188938796113827566343953931415675094776671858102407299177435981049518177375558984492007625293313543546513574399263557112333526716082203693697449219902883161168449195492568665049026439960773597150580255607193027794168349227007200775101378065574988083357251288168394686592208350852332722736568561127113410708187208865004115726338537230018821097191010597288191744247698341421990006676825671810814634221703097183980045795560192021250009772137375122556465715088435009010345948768006875394283086854490808859102679774376567835046948818499153224454604661502618373516101527778266217988659809344930983624086652056348787703027056777315827897370292226197399345186869517545711448072728781085713591788405090563844219335596991627586601354318454460295110581549130951977988931787947759238086507992203448589823489600374041672390627021042479619527062365596321991543162860899661999620510145625976989128633497902760676259987377541469454347028932256600577058676570593821983810177626209020445398760899884913558083349368928751486334312786175971040769473798893298265714697763575138133947253874100074161897053013184708931200430887283670614894359059777410110653279980776670089763350930765495452344114104218216124635778365818068204221584115144508331420507563690575798301589345201683126121694596973418861753175924589565197618268875987855239570160708167272556470391837922333031679796476242711035178747770312915584424459982076117563341757342812652682671148577932118158764219027035633971496166535343355002450365386941599266167463940721763456126836671344469843689295314944) (instOfNatNat (nat_lit 2557913446735254334717041926210241654339161487604484811336317369242679128595673148644316608084097499592784865073879802418948424204042189724276046648283837780655591569927798558860927518638137222383652864943285876790419037455509010932100596954511233991139120962940370175305293590183902624800056671718401145389692861145798713585204785935901918528838034986088917329308501245261757909705016122267591419263947074791755708345886870596747655667926557678810500788493024498320633588901051428007597569123713436220614350215896417082990905896946775559373342359256599101869387180549959539491059936252760716117414435421278915462325601604152316268330709149991572796493413102273866818150761583065667082726795669724330821617123438304758784273065005564768426471850827994320972779655357658359380426017070040522572993188938796113827566343953931415675094776671858102407299177435981049518177375558984492007625293313543546513574399263557112333526716082203693697449219902883161168449195492568665049026439960773597150580255607193027794168349227007200775101378065574988083357251288168394686592208350852332722736568561127113410708187208865004115726338537230018821097191010597288191744247698341421990006676825671810814634221703097183980045795560192021250009772137375122556465715088435009010345948768006875394283086854490808859102679774376567835046948818499153224454604661502618373516101527778266217988659809344930983624086652056348787703027056777315827897370292226197399345186869517545711448072728781085713591788405090563844219335596991627586601354318454460295110581549130951977988931787947759238086507992203448589823489600374041672390627021042479619527062365596321991543162860899661999620510145625976989128633497902760676259987377541469454347028932256600577058676570593821983810177626209020445398760899884913558083349368928751486334312786175971040769473798893298265714697763575138133947253874100074161897053013184708931200430887283670614894359059777410110653279980776670089763350930765495452344114104218216124635778365818068204221584115144508331420507563690575798301589345201683126121694596973418861753175924589565197618268875987855239570160708167272556470391837922333031679796476242711035178747770312915584424459982076117563341757342812652682671148577932118158764219027035633971496166535343355002450365386941599266167463940721763456126836671344469843689295314944)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece164_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece164_q852_oai
