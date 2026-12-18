-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece527_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:24.731885+00:00
-- url     : https://prove2.me/submissions/3f34f2b0-1533-488f-8f3b-5429581d1f7d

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
private theorem piece527_q852_oai : Chunk 23156573664 23161953896 :=
  certify 0x4e5805061fe0e46424bb0a2003882527f3756a0ff114043132660eaa20615b096da601ec5f00c5cb2b3658eed862dca797d0022481c9cd471400dd9eabc100a5046238af30887d4e381e81c318c0e9b28fc00cd4126b9d779e281ec12d1492b43fedc026c23af944f78f86966c12a80794eb565ea51134f47e87919032e2573de63804547b7018677b0cc7e87919032e2573de6380d04eb8a1cb200025ffff0c3083e9c37cb8b5ca39204e8a8950bf9119eb6012402dd781be7fe0f056cba48076a8f70ec2c1e94086c9032f632556120e360c972581ae26c3be71224c4745490325a77c6ba4cb0b9ef09204fb71cf93c481d12eb4700b1f8111d63f75c3d3e3810d7e413af804f4dab91c01e4dea9fef2c097a438e07c4cf2a9ca7b4e29e6c700bb7f383cc96133b1c8a014499eb110c3e58dcf140dba651ad0287ed47b6280385c74f79eab684350c0406cf9e2f7c11cb8208029f452fbc814bf0741034f556306192df69c8200f92cdc148a72355f040c7c97c161e115b99e80c12d73b69aa8babcc10221a755b3e7cfccc3e8a06d0d914971961eabfdc7023ab682ddac2911d7a07201694e15b7f85d55924026642dea9d2d3b68a959602749997f93499bcaf403c278103daa5d61d6e8e0766845a20cc63333b021c73984bc1b6186b2181472ae1ffc9b1b76ec031be1a32394021c1e81993b3304135873638c502f819714356c8e7448201de108d292faba0e5462f9540fc87e7ae78a6d1a7a6c1a80ec8a0b5d1140993c02191d2e8cd50381060808d0a1d529c345febc552c02ee3cfd750ce06a9e80481fefb5da3c6f6db09edd5c0e942454b8ce9665f1964ba2bf86ced1f4e3240bd26b0f8813f79bf7e01bae65645ab22fbcb0c334029d244a9e1ec565ceb581698f49df0ebbf12403489834f460cbe687e01e4923fb3ad1f79aab9c4f00f6eb9e33774861c460ea9e29ef83b41911403b7de29efb2940e5c3cdfa601cf9e0014ee88ad37ee6921d8fa014b9a46a268184f4bc7a422da95dec500e66850897298e702a3c6781b6404891538ebb5d0db5b5d7024c7bc7e02356de7555b85e9a917909540ca7adeb83424fd1c7500076ffff40bc72ae73d9a42e4271c062fe9e778e77dddaab196044f760fd7b1fd2385154b02a47416b42b273828be380682c852bbea99e18271c0a3b96501252a398ad860482593a8ca8a790a03140c235a02743b6d7f268601f5316c5a63ac19d24303cd2e6f34be4db511f807fdcdee9ea0f1737b0c902030c76ed7d4d20b15892027707b2ac47306ea59fad785b0342a2c23ef7cfae71f9c99e9ffe746ec025899745640cf7be37811e8381c7e2d4e5beeaa7c69a1f31c0c7daaeba36ac901c806186fda1bce67e5b8a4903068ec2c0a5f211b74656de3c95093c3d6f74900a13b714f97de4b97a01e6a791a5deb199fc3d35440cf2ebf65e1e0bda727fc6a0625c46adc0ff14d032b83ee1f66187921e18066785d8bd8f83e01fbfb795c016fa8764ac17b4375f11521ead79f5ee005c294f008e9c9027a66b61a9aa1ceb1ce22628f6624b023be7fc1269a7e6c5f81a4176ed6a944f81348c2d0421a5989ee770eaeb8e539ab63b713a9458a1a8b2402fa09d1108315da4001d3fffc3d05571af6a122ed1a1240d2d2ca423972f9d31a28074e4a497ccbd819bfd14d00214fe0a5f197540b4b2580d277f47baf1bd30c6d52c084aa8b31de667eb834248073236a4c7eefaea8e94901eafaf049b08c256b739204838b8b22f68e9522c9240cfe03f648b8db63081a480570e8475653b92dd80c9016333679feefb5b0db8a03f595ff1a555a0ba95c702c756192c0408c247a02eaffcadf3da69e4cc303ff4410c12286179ca1803f260c102fe7b139015334c687d7a6eeb121819a0f48d0e8e081dafc037c864626351c3f7a8604ea7113ffe698db73f0380e56eb4834c31f98201526a3035d4af0f2e19240250aa7593cc1057d7e075f5e1abef4318e39b64b0328158c89ca766f88c465813cde5027269f6e38fc08003880012800017fffc80005800038000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23156573664) (instOfNatNat (nat_lit 23156573664))) (@OfNat.ofNat Nat (nat_lit 23161953896) (instOfNatNat (nat_lit 23161953896))) (@OfNat.ofNat Nat (nat_lit 396747157290330668216588237264335744483621969326042488574678071056002834954295809760922280041464945256922453915273076649418715154222546899803952102077558589449931089008335588554729266919342749371104525281392064910758343179353327710645384761729497542042896229464316619765845495227082224543136688458641542300296658353692829785778437650133484466907942859498024275378297381110649799725507883939142575780848986780460857732925666248265814140047883905140885364082768125218709180994181374384482653225765166041390732978572918621423926053862877216666888672156313530158866894919664435945068582108983125556061433914559469286142437499117828873944133039228020760494008696042470315517718320653461158790542115355984531336814394851827127556339406828743966582430835069371522015689248005057005791997620615491428580851578883561958156245932820709375823974651524087043158968831399601168150036585190537951097237181687184831504295056013427824401640011140177581572407048724727456068238746162362053807999549510020351731336542831119263188483799164710625374557099068921128455106074373280028790850730341660528252278556972953390022094141759773758855465273365086498161873221756181564880000555642115565992675310746284732711656049926157704188670255795679941567876971337167742051287531600162732005641211500137768001036660466038801588571507661092814841005855235480948717413863285022012140753333952527469982618344167342540309743920946611065548078193759983103680323004357191106033697268168844953924352187817660921641356030347434634143460028076918572376997233451509369047759384536152939583904176903917788547506915150570214705390521474309069650917337950102671866807926707160085698318948668217856155160182452360013089945419730750992231558663296867885687482034064575643194033570319922848098037864715776919878334310089560371894764794967269623201086031550813268744527213883468018957186906102203678913118797782811133200787602521894730295207280051940483919823380214527058169484603874446452153695847927954659243371012349782927047525992128497324020967161396914583200502039023453094834576817336291044720349156516315600740865101252879773014906787828200199424452726730687583955980538477249638328609399300434693351239002478438057408663936379159653377365526267632904186637190886860270619005336813564200567888012780759032433215691766734726968833934997269368474983602571447335061940862809260529058394077943166374705725914316527579449762211498706830293894714464019484293948318574834130000663726564880690435842820064325032938193898794250860952812840653168978177223693340777716730707493912585660911855154088742489585001948013700105248315659189691237437630225559473556262012327152175064101356670956719758346538449480319031855696459358421236380002495365641572270725204112621569162603901140667618201643219775649783137700281807541600051010117692980885796914480269929084979577580604924174736095160572200414042730482373969806303054858293931489364947790449642399304986748120601747904316211904548449013825818074949085324882451118372981916158712158798979474951826294204636537518983953515844697180490305390855012766925127737452259417702863941410960939810860765241111865282135391001694027668054905522608388812725239323416078404240984629928991856940799618518690753788501712610790329178624297343236749680423279504614676868342097325677120905500743906861145153481793087183812995852854631391125941101475880479032767452619086079739218757816899269325647394132487685219343366853407239319830262273835020661356893507138749970781828566056695497067573583398245017097103735164814400961273646529473709062387784808301854725) (instOfNatNat (nat_lit 396747157290330668216588237264335744483621969326042488574678071056002834954295809760922280041464945256922453915273076649418715154222546899803952102077558589449931089008335588554729266919342749371104525281392064910758343179353327710645384761729497542042896229464316619765845495227082224543136688458641542300296658353692829785778437650133484466907942859498024275378297381110649799725507883939142575780848986780460857732925666248265814140047883905140885364082768125218709180994181374384482653225765166041390732978572918621423926053862877216666888672156313530158866894919664435945068582108983125556061433914559469286142437499117828873944133039228020760494008696042470315517718320653461158790542115355984531336814394851827127556339406828743966582430835069371522015689248005057005791997620615491428580851578883561958156245932820709375823974651524087043158968831399601168150036585190537951097237181687184831504295056013427824401640011140177581572407048724727456068238746162362053807999549510020351731336542831119263188483799164710625374557099068921128455106074373280028790850730341660528252278556972953390022094141759773758855465273365086498161873221756181564880000555642115565992675310746284732711656049926157704188670255795679941567876971337167742051287531600162732005641211500137768001036660466038801588571507661092814841005855235480948717413863285022012140753333952527469982618344167342540309743920946611065548078193759983103680323004357191106033697268168844953924352187817660921641356030347434634143460028076918572376997233451509369047759384536152939583904176903917788547506915150570214705390521474309069650917337950102671866807926707160085698318948668217856155160182452360013089945419730750992231558663296867885687482034064575643194033570319922848098037864715776919878334310089560371894764794967269623201086031550813268744527213883468018957186906102203678913118797782811133200787602521894730295207280051940483919823380214527058169484603874446452153695847927954659243371012349782927047525992128497324020967161396914583200502039023453094834576817336291044720349156516315600740865101252879773014906787828200199424452726730687583955980538477249638328609399300434693351239002478438057408663936379159653377365526267632904186637190886860270619005336813564200567888012780759032433215691766734726968833934997269368474983602571447335061940862809260529058394077943166374705725914316527579449762211498706830293894714464019484293948318574834130000663726564880690435842820064325032938193898794250860952812840653168978177223693340777716730707493912585660911855154088742489585001948013700105248315659189691237437630225559473556262012327152175064101356670956719758346538449480319031855696459358421236380002495365641572270725204112621569162603901140667618201643219775649783137700281807541600051010117692980885796914480269929084979577580604924174736095160572200414042730482373969806303054858293931489364947790449642399304986748120601747904316211904548449013825818074949085324882451118372981916158712158798979474951826294204636537518983953515844697180490305390855012766925127737452259417702863941410960939810860765241111865282135391001694027668054905522608388812725239323416078404240984629928991856940799618518690753788501712610790329178624297343236749680423279504614676868342097325677120905500743906861145153481793087183812995852854631391125941101475880479032767452619086079739218757816899269325647394132487685219343366853407239319830262273835020661356893507138749970781828566056695497067573583398245017097103735164814400961273646529473709062387784808301854725)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece527_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece527_q852_oai
