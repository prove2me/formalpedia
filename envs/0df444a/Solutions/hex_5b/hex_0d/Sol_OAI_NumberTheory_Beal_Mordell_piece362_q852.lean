-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece362_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:54.616182+00:00
-- url     : https://prove2.me/submissions/9a59eceb-bb44-4db0-aa40-1e70cf48a257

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
private theorem piece362_q852_oai : Chunk 11613862701 11615569192 :=
  certify 0x13d25dfb5bbc02bcd2081a0b3bfbaab01c0b903af7b2acb34081d7200432d06e83225063b01fe9fd112ac83324663d9a0158fb5118f6fe822704047c5c7a55353b5b4c03ce8801cc86e61990e4b4edff05d0ed070e585d8097028c22359751f16284510073ccaf5ec34559732042870ab34267b1451c0bfe74ac9e9c57300f8601f903894e0d68646ce2b8d30121354d5cf764c571e99e2ba7349a779ae872cb01ccdeeb04ec12619a047a529cee6df9af403bd810660676a8c5f7d60aa80db5fc5f44738b2dbb2f05b2c64ff3befa5aa481b628b2f4a9534853d006d6ea874533f7dd4a5852eb813edb76ca7d7a5eb8f8ec0e7c33ddd70aa5cbb29aa013dabcabca752ee1262230e778971c5be4a580b3128cd332a8b45ebd1acd29b674c5af920139f303717ab40ece914022ee7e4f0d2bfc097e019e5e2cd28b6793af3f68d3004c6bc56313fc2db723f550caf4f1a3f5ac0f2c0bf2d5cd1e06f5d91487f70d59a39ac63c300cb97c1f30f516982e8d8c5df170fcbf00d7e667974131afb0be0cdc274e8bb05cf00c9534ee67473d58d6aa5804a8fc7406085c75cc1005c06f1e1571c266ca749e5b201de6e5ff95b0c3743ef8ebe0c82af7ca0831e8923aa068f89f246a17db2dcb80261cca6bf8280855e7802833f563f202cc8f46c506223ded815463803849941aa8aa41ec341c85266fd77e0759d525a08220acc3b828dfb635004149e011df7ae2f030aec80ddac28dc00173ffff64c038dafa190ce7ee24b03c5ef4091f2b32f1b366580e92477a1f7923ce4e45030e3d56665e64c165820436734b4e1a147dc2facb010fb63cf07045ac592c9207d6b147d48a3ab74834703a65f5facd64df21488a006d5e101dc947dfeca47038c273dcf38d656d721808461452e476724a3f0c07c3430b2bcc417be888e0572584d97f2cc400a430191360f79e975c3d6c8a03df108d9e13014941040ebc70e2555ffc46cd8604d112883fe3af0bea4300ccc4b2eac7330257a01f2f8bf7599d35e2bf011be0ac1fe07d1da1f8094f7d7abcc8b567afc0c651c9ed27cfe11c801c99310caa69712efc008b7435058dffdb2dc248107ebcb5632c8c103d005100914829838a524492066ca16f8d4aac1003b1240a2b01c7ba72b3c6e00ce14625ca057bb48fc7007cfdcfb71b93f372008dce2e8b13c2f6ce430269fbb1fb1ca046a0588cdae3e1f621ae40c4c9c503c6c4f298386023a102c54bd711fc3506fd3006c45b7db780bf1b79a2ab2058799f8297164900580e63c77e468e51f805afadc7298d73a44d0c064bed6aca9e572ae78604e44c6294b74c93ade3240188e996f4bbdf7a9e8096908f80f68bcf3dbdf4d0194c295f50aef59773023d5b6f0a7cc35c91c0ed5624caa0b1171c809659c0d94fa0ee97a262510347397d0f4f6b1973913581143ece47383a84d00094b0d8ab540d0f0820295dea60218596fc82a1340baa2cdd485a418689c395e8ee490f2bd6e32c02203584b2144f946608098a763ee71caebd1e769b4c0d9bede0e15155bc39858b163aa101e90402a45db364cff1831e806ca9ce490bd19eebda465101900bb6c4e315469ca6261c59a64c77d5fa9240085e799c3f1464e7af3f6033f9b081dc500a58907f669d8a89d80a13a1c8a16c20c803bb594c0cab4fb4966f375a6ece6acd1dbc14e13ee449038c97a6a5273786a016306c64f9e3ef2bc971340641177e37e685dae5fb8438752dec2c416ecf0083c02c3650db0647f8e5818d61dca101e65b045c500aec15f0a4d2b4df7a014aaa41f067ec90d01ad37d702f908edae618fb5b7a587ac962bfe8ecae6792d4c0c61cbbe88df79da6e6108dadf5fc721e985b55101c9a98ca87cd56890f350c118b1bfcbbdc900f303d27570d5585788d81d3087073903dc6fb14dd4932162f1910014cb29dafb07d700af11b03a610e0e71e2126cd2d1e852a23242f1490be6b09944fb202020b467ecf86c3aca6ac20c3d000faffff9f3539180e2ebe1bb045006c3270fc6af186fac39207700a705d179010dacf2408007b8006a800017fffd80003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11613862701) (instOfNatNat (nat_lit 11613862701))) (@OfNat.ofNat Nat (nat_lit 11615569192) (instOfNatNat (nat_lit 11615569192))) (@OfNat.ofNat Nat (nat_lit 127247871998238536899964029823360780472730874932513830808942083440880181816604272873632570343566674089054225942979504585444634626933344509388839592996875652215750768358531777949679801606187953662196186759723680710664447770573387810128528039865036227855894975692426394856420235363835575803245327321259474639107195260602828837280057875269071258376493939981860191181889826493047930161229862086518253627144872001854899401168734864020467802663968935084618115118238140300161529147422744552962791911289809053723727881970649782504430848504098424481015839562511265441417116120396451471053550186458346364010306897033576122076856058299734597660592563993257018267664479463356288726735753503961059328167791932159505211962679121769411906574615758517088589621618301581984374409188287839400533161411738532319744663254871798129914235547342689102766972248363993100733667338238321495269354613649967967743453027717219872658363888642196081815389589923803855388065492927173962286285138020175017762768484641382511998363132875073850482902622581420842650602385409138550543117918215401477856613747525728983740030337197698949299067093524575329321552690759672277815485495765685827676145431268775289638050307202062908020305518088385835925914533234324720319645486031963926528373571108009305898192420676214523955376749490248036503505971254834164506830144254150389174114552601620003961150510550055984826228142840523458471795546590013909718948131890567933797133504037214932682871059178437847960890363094653793647330074438618818740668316439375222855717478188977423066456890604122311929591886983371654591421162688993804743276130186403064916139126323567323954982888473386974417343471564849799058852348534411960606557802107196678310941668034551341066671232638648860561923310718223402456749704414246791006677253107481019417661395941362018549413595262101845230914587845755706225053659148426394686762138666609901704317276448457967688627066210898878521405003101205290932434656559409807282658271204601193117513841317527413807904453920181454656913032209313280399084542797430185962054319934323957370498973374060607668716858093280913028923925229378702636400231543252277103383009463215695465296203418691775433211028754831469378639982745856820280890864014582323722186554855010847548149084029844092935621708977473740832082168030897430486779768834479475464829525925397992116856574450512033335116647644603438800139284907572333723814822292856914449135010480674481465963269788810521266152486457297649587722473384440103365333452164031380261929614214721008666875207249052908083688567799048090555276197332577366480770094954411664523002295803293585334736481389300825314073268412676185520314519289271806213282880420539008383506680417900374005671220293347281418638115736319014446387338659970885546329828911949236063158010269865770983715356725171373098966101072046612741194607600895273959003321013093627541183219803271637066548415696749107299870507139961084028999576593320384576789642424965482325303337048945286792003029781106823818244723765987231516807602470251679872768394663914342830170278025438617877377206627004231083403996096762464228244293411132814329515490572186908099544294794078768795497527381314010412957492624709353460998317803328589435527331192399072271359804487455671986483846174519335747843991076389637613753274177531456847742576064951612979476399729821629564113434907545916915426193404441250797071669147463778900646233315050721839819338033552668976558866672431114271950940507792490048455648890758328887031596554957700430718170146184120180679940723476686107694128198483896069769543237912470423182574643194332971010) (instOfNatNat (nat_lit 127247871998238536899964029823360780472730874932513830808942083440880181816604272873632570343566674089054225942979504585444634626933344509388839592996875652215750768358531777949679801606187953662196186759723680710664447770573387810128528039865036227855894975692426394856420235363835575803245327321259474639107195260602828837280057875269071258376493939981860191181889826493047930161229862086518253627144872001854899401168734864020467802663968935084618115118238140300161529147422744552962791911289809053723727881970649782504430848504098424481015839562511265441417116120396451471053550186458346364010306897033576122076856058299734597660592563993257018267664479463356288726735753503961059328167791932159505211962679121769411906574615758517088589621618301581984374409188287839400533161411738532319744663254871798129914235547342689102766972248363993100733667338238321495269354613649967967743453027717219872658363888642196081815389589923803855388065492927173962286285138020175017762768484641382511998363132875073850482902622581420842650602385409138550543117918215401477856613747525728983740030337197698949299067093524575329321552690759672277815485495765685827676145431268775289638050307202062908020305518088385835925914533234324720319645486031963926528373571108009305898192420676214523955376749490248036503505971254834164506830144254150389174114552601620003961150510550055984826228142840523458471795546590013909718948131890567933797133504037214932682871059178437847960890363094653793647330074438618818740668316439375222855717478188977423066456890604122311929591886983371654591421162688993804743276130186403064916139126323567323954982888473386974417343471564849799058852348534411960606557802107196678310941668034551341066671232638648860561923310718223402456749704414246791006677253107481019417661395941362018549413595262101845230914587845755706225053659148426394686762138666609901704317276448457967688627066210898878521405003101205290932434656559409807282658271204601193117513841317527413807904453920181454656913032209313280399084542797430185962054319934323957370498973374060607668716858093280913028923925229378702636400231543252277103383009463215695465296203418691775433211028754831469378639982745856820280890864014582323722186554855010847548149084029844092935621708977473740832082168030897430486779768834479475464829525925397992116856574450512033335116647644603438800139284907572333723814822292856914449135010480674481465963269788810521266152486457297649587722473384440103365333452164031380261929614214721008666875207249052908083688567799048090555276197332577366480770094954411664523002295803293585334736481389300825314073268412676185520314519289271806213282880420539008383506680417900374005671220293347281418638115736319014446387338659970885546329828911949236063158010269865770983715356725171373098966101072046612741194607600895273959003321013093627541183219803271637066548415696749107299870507139961084028999576593320384576789642424965482325303337048945286792003029781106823818244723765987231516807602470251679872768394663914342830170278025438617877377206627004231083403996096762464228244293411132814329515490572186908099544294794078768795497527381314010412957492624709353460998317803328589435527331192399072271359804487455671986483846174519335747843991076389637613753274177531456847742576064951612979476399729821629564113434907545916915426193404441250797071669147463778900646233315050721839819338033552668976558866672431114271950940507792490048455648890758328887031596554957700430718170146184120180679940723476686107694128198483896069769543237912470423182574643194332971010)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece362_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece362_q852_oai
