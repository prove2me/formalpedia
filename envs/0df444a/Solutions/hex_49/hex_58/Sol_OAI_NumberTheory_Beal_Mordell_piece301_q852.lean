-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece301_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:38.350485+00:00
-- url     : https://prove2.me/submissions/74eec9e7-74c3-4bc2-91c9-82722329441f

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
private theorem piece301_q852_oai : Chunk 7722456904 7722561160 :=
  certify 0x1ac940569cde86a3e8aa4806181e357f7e57bfe384900edc1bb6a00c8b1e3e18131d4204cbd1d8e505d1c0687f447e9cbc8ac2afa480d22bf1fd9e563fc24af2c03b64f5df2a05252e292480f5ccf0ece567b35644b2c048dd2cdb374888048fe480b7562e76ac95d6478ec9016984e33fe2da200dd8a02d508f0dbca9ac16cf4702529a04c75a15beef7b9206f017e1eac4e7bd33f140590e12be8d6374c19ce480b5f89327d91bdc113f1c0704850e08c10cb330de48102dc217f25edc4786c500fd84b94b050c6dc6a63818f11ac6624e1cf972c5026b61911c404b2bcdd8a0237bdba066d64cba7bc7015f9d651e26c83efebe3801e2b9113e9aa49ffc101224b72c671285e6222380ab7f407ab76670cc491c0d8dc617993ce45de5e280894fdefca1463cdc06d25fc52b870d4ae6c8e038c19f97eda880a4bf140c364dd8f334a404ede2813d0b74dfaa4bf4b900ed7784d87677ce0098a05317f8fd6d28e6b8731403758d8e92d554b4676280e4d0eeaaeeda23f5d0c050bdcdb3bb82a07cfa280f221fcda6616ef8224501876bffe1d97d6cd868a00ced30fbb51aeb3984303024e9a6c1607c88ae180fd5702fe49bfab1bd00bbdd99be9295f8d7e1818cac2cc5ae1825114101bfc239fff1de7f272180a714a8c665c152d970c0305da912b618ecb97e03234355d39d4fd8970407c407868ebd399357e0764a839f88692da73f004385f791f8057e75f80f1ff256741202a0efc061df9545ab271ebde81bb30856800b0635afc00f67bbba19ae19dc819954484ba53b404b2704d0201bf35fb571aae678200437b18c7b20db93bf036aba9a217a23068df8066d57da0bf70d8dc061819b7d9bdcbb8ea64e680d45627efd70a2a042a7cd00e51fbbda5715e58df80a073d0a582a2d39fc9ecd03634ebc213a0719b118a0185a8039d7f07223bf019766dc7f19a5d27200462d00d268640c2f40605c605dee785535e819854e994f652452fa4c90179753ab56c00a54b38a03e4c688b29acdc5bb01f59905067a9cb8bb5f2580f4d45208ec7bba7cfcd2c029c51b3722a241a80ef6be26633dd867c2c500be6fffd066bd78051d092cd51caafe3d01f9b357dca332855d80cd7244236d9fde5bd01e785b5b419156679999200b70d9a140459944c6c701d357d866bc6d6ef7a0303023bce647b3238f26fbe9200823b3b30b040aabb03c3e0d1b5510de25d81a097521ccaad82dc0738b93e341545c5de8098431e1c1848854ec06861a560ec64d4b848e4811afa5568bae7e91ecf1c087b9f6b26b7e83d76006b746b0747168538430216202b6f14aa9eae8201dc22b46f96766b70000b42f630229754fb8a0479f9c8f95427eb700bbf0bfffcb50e607927d7fb206caefd97125c3b4e3f2f5ea8c6a8b8456783de9bae02ad93f076c5cf6bbaf9f8e116f69618e27204af14420ba09e9c36514079066622f2c3d7d188601ff58a28906b1e66858367d700113b36ad3fa48571f55c00c45c91107c37714041367f331191c6fd662803efd583b9d24307f75343d50039f62e09c9907f71f1f8a5f14e048610c104012fc989fcea6796ae0535a601fbe918e6f234a6e3e1420d17fc232a18f1f918aa811d09d25b8eb4cb38f4ab72eb41ea730ea3cb956980070635c4a6d9aadbd9d93bf2025bdd1e458603e405a4a35e88cba5c3006c25e9f569c11e93063beaa0297ff96aec7f8d2e3cc85946640409a5b94ede68195c471b40e0222c4b0c02bee55d7dd0afcd84a8e03455f4aeb19f5127f0400ba3de826df8ed15715aa8ae02e53d7f65f2f968e3cd59a2822a22dc1a11fe48190462939782b3ca34100cb6c4c7f3b366c0018a0112263bf3a6b6898e138d957003c7be4fb1e4899b7873635f3a15c04d7545fcd00b57e3fdb1daebe80fe62baa034f6aa561dc9572e3c800b1800208000b8000980002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7722456904) (instOfNatNat (nat_lit 7722456904))) (@OfNat.ofNat Nat (nat_lit 7722561160) (instOfNatNat (nat_lit 7722561160))) (@OfNat.ofNat Nat (nat_lit 140404687591025280629779761569164522792559322911152982435543574425165876927352575015788352852262462870533288164200313263666036371891750396797450050345056730659871175194925965353684310626285043209118151051775415031182455137386321809564452687773712986131064952376722266999508581502949264109498928655279233691213159546566630232253664304761950649061336024390276750729847618911228411790624464545962264163619740059647840698365789230469234820658905857528426301927356465749959900423842485169844558927044710974788842813416917658642403583289930813055201679724161532428409046928879592520437212495275129652961504292179718512360792248039630898704535308808200326859179655243159798964622586403588512690180201796321102108614829819268899352683843878858156680437966310518270259281534079919687382645666857623741665168818177284564490600409374124150169383876928304129620584546479797340488910400270793565012079647101893777286205141211608038363051886211928858041383889489589407942278212522131057670365213622183686371299709243960110524277736994699757932696963221509725659003455644018777166845596018678332710476387004238170876488040317548498112250586532315102082415016872174932661400552027853190904521433700387985610250433326161423676094459840972144208334089142979548644674559360617295456575383431697905618257101918479096728046464012685804889643202951156080171003250391461662498204339778974311133723348160044815070567097571490542014573413179812052281007583217134581916837829300759258850223494734491631643248752054458474142682432116271208605917063102809330973219491527835496625454134362474404412013248635073766063339836099050581527467907268271897350908407188022423953794429056995866660374725013893969825315299222679057688778630151162163772048579063792100521117681245553129227494871280657346645014704492169919032434028436946130162855282956393049072892418148071499021125591783061524884862000062408592476994134851013188382378864500932317112305496521446144944022915062218962457283804915575282462559105318931952320338319028210105255564137292565119139178911667526276467178159844644331076892288641523620052019219813394238050664142979758986299979297166304249450415088530046354076128691596239848169099039581124412173894772233858609808251273967892626576307311617471151677482307113078855358135488609856800335869056465365410444877542897073222729819095530243892696212768832663315582909391608251612233291573447815203352155093751307788306879762667014216311219050473456726404030960213254324943442725142578309244999844048513551250837322139720548978071046832159340800120464432110848196682325347323683559136139733354224492805125451625545818405472520796435147748840852860348204071349164436218277522902716441837647630244695693985138024998825168068483003149172766903794738417906979091872999747899859318148073276048551746484080737393864296705177483717514741665974513601310962182332214318169744102356052879782650228696007439714725226627640856498495517027152958707784240464039658383380653333883643642327871659868109945071922592773695547270900782970979977149628248981993423145046590780404516788302773358024847413307557863159506221429597444144714848752884759231849673659591884446806077831026809229562666561681617779106462220681966834376866347969868168795365600810694920253744354404245565001969586986953186196474832394914029106277494276702463766675248747593012590934540856877902965959079750275656852740009704254697488515073) (instOfNatNat (nat_lit 140404687591025280629779761569164522792559322911152982435543574425165876927352575015788352852262462870533288164200313263666036371891750396797450050345056730659871175194925965353684310626285043209118151051775415031182455137386321809564452687773712986131064952376722266999508581502949264109498928655279233691213159546566630232253664304761950649061336024390276750729847618911228411790624464545962264163619740059647840698365789230469234820658905857528426301927356465749959900423842485169844558927044710974788842813416917658642403583289930813055201679724161532428409046928879592520437212495275129652961504292179718512360792248039630898704535308808200326859179655243159798964622586403588512690180201796321102108614829819268899352683843878858156680437966310518270259281534079919687382645666857623741665168818177284564490600409374124150169383876928304129620584546479797340488910400270793565012079647101893777286205141211608038363051886211928858041383889489589407942278212522131057670365213622183686371299709243960110524277736994699757932696963221509725659003455644018777166845596018678332710476387004238170876488040317548498112250586532315102082415016872174932661400552027853190904521433700387985610250433326161423676094459840972144208334089142979548644674559360617295456575383431697905618257101918479096728046464012685804889643202951156080171003250391461662498204339778974311133723348160044815070567097571490542014573413179812052281007583217134581916837829300759258850223494734491631643248752054458474142682432116271208605917063102809330973219491527835496625454134362474404412013248635073766063339836099050581527467907268271897350908407188022423953794429056995866660374725013893969825315299222679057688778630151162163772048579063792100521117681245553129227494871280657346645014704492169919032434028436946130162855282956393049072892418148071499021125591783061524884862000062408592476994134851013188382378864500932317112305496521446144944022915062218962457283804915575282462559105318931952320338319028210105255564137292565119139178911667526276467178159844644331076892288641523620052019219813394238050664142979758986299979297166304249450415088530046354076128691596239848169099039581124412173894772233858609808251273967892626576307311617471151677482307113078855358135488609856800335869056465365410444877542897073222729819095530243892696212768832663315582909391608251612233291573447815203352155093751307788306879762667014216311219050473456726404030960213254324943442725142578309244999844048513551250837322139720548978071046832159340800120464432110848196682325347323683559136139733354224492805125451625545818405472520796435147748840852860348204071349164436218277522902716441837647630244695693985138024998825168068483003149172766903794738417906979091872999747899859318148073276048551746484080737393864296705177483717514741665974513601310962182332214318169744102356052879782650228696007439714725226627640856498495517027152958707784240464039658383380653333883643642327871659868109945071922592773695547270900782970979977149628248981993423145046590780404516788302773358024847413307557863159506221429597444144714848752884759231849673659591884446806077831026809229562666561681617779106462220681966834376866347969868168795365600810694920253744354404245565001969586986953186196474832394914029106277494276702463766675248747593012590934540856877902965959079750275656852740009704254697488515073)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece301_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece301_q852_oai
