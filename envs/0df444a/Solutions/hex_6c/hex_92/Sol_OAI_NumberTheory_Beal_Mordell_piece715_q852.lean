-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece715_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:50:19.660322+00:00
-- url     : https://prove2.me/submissions/a168b84d-6a7f-4cdd-b092-0336028fd4a4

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
private theorem piece715_q852_oai : Chunk 42786724420 42829686580 :=
  certify 0x53a70c91894609c1d8064be6d094f621f1041012fd3e9a36512bc5fb8a052124d3a7032cf6ca4301d28bbafda4fa1482a079a01957e3f7ef90e9d384302000920004a000d2000406cdaa8c5b7f3ba3148a06df27825e2184bec64300f98942b195da4990faa5809a8cab227d34b812e45034bb551fb0a868b8021805bffba62a7309e28fc0e2a687848972400ad6a480a400510c7bca9db902000c600034e888e954343d03b56e2580324d8b2a4dd904806f1c0eb7d99ce05d10b59462800c2d01faf66126c39cf2c049f5473681205237606085d6b28a1948cb065cb0054e6677c57d7341782011f38e471429b30d897cbb5402eab9ca164118b6dd40017400050fefba255acda57f6c470354b0e50da234ee67a01da9cfea53aad86751d84f00b3addbb538f5c5c421810005900011660091bb754f0b16371c011b32c1b5ce22b09118e05aad044bbd322a506c3009eb11fd90af5715df806a3e3a202b49157603f9ced900d1ad6a51e7060371ec0014c0002826829146f785c125e9240c79773a80c2b49f69a096012213b89eb89cb10484701732a39f59d840e0e2180fa49e51e55ac8d84b0c03e44094d9a34c57c7e02f75bbfe619973c3400b340d5ab2f9477438fdde81c69c9f582b4f943902112f76ed70b3dfdd807c84fffa478c2874245005f05335513912f8b88e5800e379a39a797b1020009a000092117b41bf0a77a29a180c3e9b98ba4ad0ac11c50200091ffffc6b50a2b2af2cf3f2a0920019f71cbad067a811312407a5d0da3ef11fd5688606208ee09d36760f2f51400db2a5ed9ebde8f2a08097a2f8e785952c63d036ee8685d3d4f803a21801e6c95f5b7fee6f3ab44d032aa16a323b0bc61d7c6c6321d2fc113691b432c030ec83adc5b37032986013f65cf86abc3ec391378b540d57a025132f8587b00042ffffa0fbfc0028f3f9bc4fc50308ebecaf854e90bcc8a00e30131475fd312af4013da4941c55ff96917182cae07b26c3dc06e00ece3f8001f7fffae7a0703efacf3228a3e48100038fffefca98b01dced8c29c30c033fb075795dc04a80e281276ed8be5e6540d05f1c0cec47fae9250bb1c8100034fffe8e8849fd4fd0dc9983bd2c074555f15f1c4cd0bf22817b0a0e1d98589ecf50c90332fcb6ec3ebe4dc1f8002ae6b23a866bfcb9b1c02f10eeb91d43b59c7e04000c3fff969c1f59a832febe80f95340800177fff78000e7ffff8000b800098000c8000a (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 42786724420) (instOfNatNat (nat_lit 42786724420))) (@OfNat.ofNat Nat (nat_lit 42829686580) (instOfNatNat (nat_lit 42829686580))) (@OfNat.ofNat Nat (nat_lit 6717510563245269042342940289315530809235205669577955493123370985632025124069629871323156201610119220121458708061434053660991147520322414253623437335442262125427982320308898534633525373645936124038375322828470682000950970619473209314636254252525286105035493550443445947944339771202069920087046970418677565697479057429782451179908198123423121357823382707800701018743200247088908036282227032455706489420491490835442319290125470519693270784477754086185350061831291662102233186550484724925510478274194500655142919618957038725646773499818181910446054629203494166540778992096303818905602720716981542739833754750570306383495855280811471698221664257336375790713863308666828370523743040334362124838827778593433141599491522967328385267984220767916884808685948483057663407037356031723714287165182278232728568906456454506497256712674055773548932895261774945638442237056821278385455358300419824277320131606280164110659782422687201008121359946230162896962993443763531474929617510557960926146280655089173642075204971415574910194696076648650252155076257159484011475819066924822664386417136342082705938035718957767931143674004140773283740758801129010558939293896777680764608451677841465770780396179245051569295246585018247976202167928534543647768911770319816387048459384412273662024245546800895751290563859258160337204315755782352515230101313527585839966010606208323821127226933009797685452282209774096448340454222108931150979864135597088512035723520315518431111382176492947775184092900564234370275672379400429669120295311291089582494034627884054168101617245129290221235766572743271719249867440122727927997414924103567305972875205603806387458097712431246708318447771963840461795933474169912600897183414865198956144683534495270063793869150864796575914845159048699163843413104454927122185995414732090072602077331150014630313247954794445303930338055363603009526432745824276975039351391852941403232046180220031944629024779615246595814364361799999126541544005022447273320464114530173115975723518794422914017062836102060528726095540294704900362275007839752228133950767070148495910334632058558226242801007523366163235956972774063527437321239778546022747675820042) (instOfNatNat (nat_lit 6717510563245269042342940289315530809235205669577955493123370985632025124069629871323156201610119220121458708061434053660991147520322414253623437335442262125427982320308898534633525373645936124038375322828470682000950970619473209314636254252525286105035493550443445947944339771202069920087046970418677565697479057429782451179908198123423121357823382707800701018743200247088908036282227032455706489420491490835442319290125470519693270784477754086185350061831291662102233186550484724925510478274194500655142919618957038725646773499818181910446054629203494166540778992096303818905602720716981542739833754750570306383495855280811471698221664257336375790713863308666828370523743040334362124838827778593433141599491522967328385267984220767916884808685948483057663407037356031723714287165182278232728568906456454506497256712674055773548932895261774945638442237056821278385455358300419824277320131606280164110659782422687201008121359946230162896962993443763531474929617510557960926146280655089173642075204971415574910194696076648650252155076257159484011475819066924822664386417136342082705938035718957767931143674004140773283740758801129010558939293896777680764608451677841465770780396179245051569295246585018247976202167928534543647768911770319816387048459384412273662024245546800895751290563859258160337204315755782352515230101313527585839966010606208323821127226933009797685452282209774096448340454222108931150979864135597088512035723520315518431111382176492947775184092900564234370275672379400429669120295311291089582494034627884054168101617245129290221235766572743271719249867440122727927997414924103567305972875205603806387458097712431246708318447771963840461795933474169912600897183414865198956144683534495270063793869150864796575914845159048699163843413104454927122185995414732090072602077331150014630313247954794445303930338055363603009526432745824276975039351391852941403232046180220031944629024779615246595814364361799999126541544005022447273320464114530173115975723518794422914017062836102060528726095540294704900362275007839752228133950767070148495910334632058558226242801007523366163235956972774063527437321239778546022747675820042)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece715_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece715_q852_oai
