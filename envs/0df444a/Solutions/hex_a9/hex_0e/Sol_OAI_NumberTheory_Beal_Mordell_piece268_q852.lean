-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece268_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:28.714483+00:00
-- url     : https://prove2.me/submissions/913aa787-bed4-40c3-8a85-cf8ca23b9d54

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
private theorem piece268_q852_oai : Chunk 7692307860 7694213685 :=
  certify 0xc007fc0066ca94445f66a0cce7ec77340b2838888a129adc648166801fb6d55ded067bfc291c05a76efd275b3aecf3a2818aa6fc6cdc44264c0ab2c0b13e98e55edeada3128960534ae22dcb91c24ac38cb004240f70dc201f5e0fe38147c1dc79bd75a9ba0db2c0a050e7464e7e439c9eb9605f9624e3fee50737fab240edf35ff2f112cc3632280bf5290ff29f9dfd19c5020ffa90da50673920b8a05ba71e7d2cd8ef103547031134094155fe165d18a0567f9613bd251115ce47027a52500aabcd91b9e1814ee890c8ee3e605f6c503a78b284fa76af585820547e57397a0020ddac302d334f9aadeac9acb25a278051c3ab8004817abb9b1c0aeb90334cfa6ec5120819ac86f118b21f6c333c9028b0fa24f47f53ab5f813f39cf29fe5c025b2b9cd02baaf856e2f018f3f0ee5811f0e24dc456676176472c0b24fd9f66c8a8f49e081554c0411f742c813174cd02c248797d5e9aef2b1262781e0d96319bea52c72fc0e278a2483f3d021a60814c2af67c53c5b08ec0b51ea0773137f217d6281b714f1b9f1c8163684503456e9b2937a133bd820602911cddcaf46e383c70137b3586d7ad9521cf8a03cf348e5a57a95a00fc70277d2c5a3096f6ae77be5816bcf2e34df13bd1fa5c903e4056bbeaed6aaa28e3803d843bb9a17407ee711c0967ce1185b9ddc026081539788c37c2a681bef1c04389cb215e8c451e6e8e057ea6789069687e317673404a26426c3f960e0e8f8e04eb0c4157f28564ddcd4b038cd263fa8761dbde6e3810f444c526c03788e2852c0a5d92e9a0e949b5efc496053aecc6a4ba10810113b340b14cf26ce761eff755fa681654b344ed70005fcbf72c08014c800db80156800ea898c8065546e4a2f0164809b61748a6e152153efc901d6e5d2cea824ea625865816191767c2b598b97282cd02b513fb32d43fe4742559a06469c5e3d67d33201c30270242e2e52d7f157a1920502a2d959dd2df75ebfcb02b0fd8f75d9c26045379206d881972055af10af409cf8263b1505948803866811a0384fd29dfd95a4cc90321f599d7bfed65dffe38146f612e52ca022e742c902c477f8cfdd95f7f2db9206d6111859f5b535bb033add244662e709c4e1814ec0e751adacb990dc500658182467b0e05720587c598835ceb35591c702711d88edac56515382058c448c0d5cb75c03c3026d96fe020bfa611df813e86c8155644a1a2fc0a36b065951b062fd96281458505358e357612fc08be2e0b35b3772bc1af96051a6353a5339f1c4ac301f5eab4ef049ee5dd81b59a87b424b73b503f41ef7eaa16f625b463816bd1c62a2422d80bd0295a3ead7dafbf8bbbf5e7818a57074d9e067a8efc0a8308b852483f925e815cd5e237a82801c87c5035db9a91269544ad7a065cb05a26f018174af140a717fe8f2bc65564e98e0515de88da343c572b04029aaa7cce711f59de814f4ce43aa1b3a8d0c10305c8bd8c9ef3691386381e0c0d3b7a30d6e72bd48d78e056f1bcaa550c3f1fb8c702d0a04da11ed0940e4c7e16c701e315d277bb1b97170e38146a40b7d95d0700317b2c0b12a1bb856fb7f8fd96481a0c7c2ac3ceb6ab901292b1659646accbf58a05225d74b2aa6a9e80b140b75996124bfbb096819960173a0856c4c7bb6a1c303022911ff651e43125be58184d3e7d0d5b8fdb77f1c0750849140b6be8e4bc99605ae16bac4adc3914c4ab340b37056b7303356604aa9e6da6d28fe868f14080160800fb7ffdc7ffd780002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7692307860) (instOfNatNat (nat_lit 7692307860))) (@OfNat.ofNat Nat (nat_lit 7694213685) (instOfNatNat (nat_lit 7694213685))) (@OfNat.ofNat Nat (nat_lit 1303670552476135168509472824457435936788008738459826633072322176691436977724253065945826174519443372379724575272134336349429703061955368793185642842978435878203325886680287228975438717894536735722206962842371354679899112824571413029352518288919032321048255623961804439233045484011274739204017394727387204153835324572643246257427912104680308198807858248347620865225080202228924221450349659257402322447849515882881453039717708859843857658711066084561064877093768379599423553117444930972716903769075784294988183013730393462820241625715399563684016506933296371333625899003523790814165237222462040900926102975109327977529521444052848115427759909166606104289627314442174957165231854539355068430475072831312539865561656853374549489060248637723738733219333208988921902604340872334580786576942173311826813448309438858883242075678141907188234636538770153950672560825253309308328091180684741985852068894567786105604768595051645891896344927556576083891870059379253950891585275443518082238392292851099517946834963398036342226486193379593743530041689222701411911453819941173595817050586771863485346268238505076768524786778400507656318025787979292080079118017228558265712786283962292477604829577216338440059589425280056484093550129696139232943950880526044658946665393497839058108883447731110096618880472780274046752461359137524740074473871020068931284156349816001362169755913044546657547663692653374462787468905805682544682060260203111166395894209788821065989877443537976772922178305357992447831711829622025270932383998913370624422059362975816119173068540021687111522860642311262899187420239669358138476314160524047971707820124239436764855706505284752760438241834531003777317962984548884731927266294674642261187403757923219259584067726629795640039319133989873732890582667045379606276548141619426583472749993814317290458989421933735929397071226760413181687824603177325216355706795274703018642220932501938585690105270421992874175808577745923565718443056878872225176017597661395562478676636276393324928143887832329276737645641432237321350669489218082044840063079660159696211520307471640893892815374788179181965214794516565075446119855389644162855705251410875799539343071756415489672254702033334929567011052366664946156708666934834456122769970478304053112212225785064122681907551798764247891895885564239327805174661374508637737147368484789808580805777217109313886315252501282630144097806330997048556503918462705546096181149159717959385858053403405173618315322910988046682232902354320339000560495403382799867597164054676423922886895538933655182074640382542803848673768530060991115494754755424322030213178234343568703123613698156924077680169442880550121550798280037015594755272308422183323227283456157186440300872153478169897467906543678475913073870399632968696232131886113200787586363958290578055911305023580583647475725946245614784539491746318349817532941744805935299972024883372200423924711617215857398519428033422013642574826284134437848610954477219868173167664881854830294131519343463457469876348820314465916815577438040910731828370657562770941631108231712491479498753) (instOfNatNat (nat_lit 1303670552476135168509472824457435936788008738459826633072322176691436977724253065945826174519443372379724575272134336349429703061955368793185642842978435878203325886680287228975438717894536735722206962842371354679899112824571413029352518288919032321048255623961804439233045484011274739204017394727387204153835324572643246257427912104680308198807858248347620865225080202228924221450349659257402322447849515882881453039717708859843857658711066084561064877093768379599423553117444930972716903769075784294988183013730393462820241625715399563684016506933296371333625899003523790814165237222462040900926102975109327977529521444052848115427759909166606104289627314442174957165231854539355068430475072831312539865561656853374549489060248637723738733219333208988921902604340872334580786576942173311826813448309438858883242075678141907188234636538770153950672560825253309308328091180684741985852068894567786105604768595051645891896344927556576083891870059379253950891585275443518082238392292851099517946834963398036342226486193379593743530041689222701411911453819941173595817050586771863485346268238505076768524786778400507656318025787979292080079118017228558265712786283962292477604829577216338440059589425280056484093550129696139232943950880526044658946665393497839058108883447731110096618880472780274046752461359137524740074473871020068931284156349816001362169755913044546657547663692653374462787468905805682544682060260203111166395894209788821065989877443537976772922178305357992447831711829622025270932383998913370624422059362975816119173068540021687111522860642311262899187420239669358138476314160524047971707820124239436764855706505284752760438241834531003777317962984548884731927266294674642261187403757923219259584067726629795640039319133989873732890582667045379606276548141619426583472749993814317290458989421933735929397071226760413181687824603177325216355706795274703018642220932501938585690105270421992874175808577745923565718443056878872225176017597661395562478676636276393324928143887832329276737645641432237321350669489218082044840063079660159696211520307471640893892815374788179181965214794516565075446119855389644162855705251410875799539343071756415489672254702033334929567011052366664946156708666934834456122769970478304053112212225785064122681907551798764247891895885564239327805174661374508637737147368484789808580805777217109313886315252501282630144097806330997048556503918462705546096181149159717959385858053403405173618315322910988046682232902354320339000560495403382799867597164054676423922886895538933655182074640382542803848673768530060991115494754755424322030213178234343568703123613698156924077680169442880550121550798280037015594755272308422183323227283456157186440300872153478169897467906543678475913073870399632968696232131886113200787586363958290578055911305023580583647475725946245614784539491746318349817532941744805935299972024883372200423924711617215857398519428033422013642574826284134437848610954477219868173167664881854830294131519343463457469876348820314465916815577438040910731828370657562770941631108231712491479498753)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece268_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece268_q852_oai
