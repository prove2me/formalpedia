-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece671_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:37.808557+00:00
-- url     : https://prove2.me/submissions/aa791f92-0113-4a31-92a0-084319086d19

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
private theorem piece671_q852_oai : Chunk 38146970592 38167967944 :=
  certify 0x5f861637d22c54c088e38032c8f3aad66bfdaec0fa8cfe5b180486807e062b91c885a88f810ca64b0088b048eeb901454982040007c0000c1d6c734a58f69104f7cb01f8a00c0bc48eb310a8a06a481766096036407147031a4e4a69aa1cc70d61809f223c02b62b216578b4d006b60c6d818c727e1820381e861ffb5c5dea3fdcb029f7fa471e76ec5e828a018afd8bdaf4b4cf43f0312dcf0785f979247a01c23091af17f0e2a1ec70094a2fb4a20c96474b3c678049937ac96d5f3b50242cc140e180c78e96a2580239025a6c17b84dc0308c1d4d57dbb93919e18a60607f81202b88432ea0009dffffcb12beb72018d6098b7d9a016175ea4bf871e6704c7033447fb33b227ccc282019f223712343e3f92c3033a12ebb760e055247de5805464fc5ee709f853d0349ef6b3e2c08eefb6892063a08174d87b60673040295ed2cada3c1502a671246c814ae7deb0f0e9b0fa00099ffff9f7f150c2b5cb62007e92074bfb5aa054fd33ef0124074de29a3c218f7a91b996062e87b321d699bcf08d240ebc7896cb9c8dabacb24801311423da9fb7df32f1c0519946e2f0c7fc21fa281149e62ade806012f5c500eb412c18a7c64aa6e8a07263781b1ab5b523b0016bbbf3155082aa978a581b7fbc3b443f9e953d03b582619118e17a452b25814f9ee7eacfc91eebd004ad8ef49531cd8d2d23804634329fecf2ea3900d3cb19afc68160b2ea3807c1bd970c37b53a98c503b1637a5d8890c47088a067ddb66e3208c953a2c9cf03c506cd75600cf96982018ad1e06049a04a14f987ff640f697b3115c9a2d6dee4613c2106342c0f2434b03844f994653809586820695ccca560ba36a961724013b98d5a27cefc0de807a1dcd5d66b521cd0da9d4c0ca16766a8f8e765bc0012bfffeb42bc35817945d73ba67340f401a34d04e26369f8607de9ebab287f0b91b04038c2df781a81aca80ea481f194e8986d4a60f9391c03cdd1ae81017c55b54196073321a2b02295f7ebf0200091ffff09922d459d2d8e05442a580263e4a53ab3aa72c90c07eacd1cadc01bb347ae481d1baea265da7d173d00ec2324262cfd0e1998a04528bc82d0114d943f0380d278e4b2e8a23fc12581d6172a073d9d07fb41035f56e09fd3b0e2799a3804f2ffa771bc0735030e2b03540ad3387358a01690bb7259d9b9caf2daf75403434a02c1cd0f6075ec0011bfffd8af4780576035595d892402b24ba1548d73c297ee481533775d4d097b9babf1c003bc20575214e26eb860517948cca1a0db1de7db340006d79092ce3f21c81cd52c00634d1f84fdd490195bb273890a0b61fe180532e9a55fcdab5baf8d843d900da87415fc42e15b7f00044ffff38cdac05a3c1c108cb4f4d00d6551383334cac38b69201eef0aaf6a9d47ec164703252fab8dbe5dc87b21813d252d9a2f75192bb092c0c504120f4a128fdc7e014ecc22faa45e7624ef240800218000a800037fffa80005800038000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 38146970592) (instOfNatNat (nat_lit 38146970592))) (@OfNat.ofNat Nat (nat_lit 38167967944) (instOfNatNat (nat_lit 38167967944))) (@OfNat.ofNat Nat (nat_lit 4105388847575728628100297522862203260921509951365593758704415790691217431035010670179197909254482695197125746575808303990903930208857114277582247250225237354052073881705664793148837482021058537920574427046600560272005182318403929921443935652163567627884822128646687614192040086785960799721886740620089323292762192569803320141065500079487173836492055920440771751720377179047421942140568069797430648352965062201796107824057453092340721098125283088652987302849041035625077989302418790069962584017998749345770253085899738188218006135868620333638985546902650605150737006803439017407699513323673385142430438974694104513781837304228040542330854322665302217549776982244349215654752264228705440854582879794552924989538068585167800312111899427892500506262650635853637177405019485952028590016675956657159303664045065336917537973186228874592484308619117784525809011194622233019971920879969262860887758826162509611701461329096519824539705351239340997973620327229951789923461861451105231031444427817066646311573927716991021394621052472936077814583677133713322085672700856633874006092989348967241856937996992042291569829087597982048494104194132892162370612735242640050155766129349854596713027349186581707631672958321981941960371988506191594244244164298570802993521573660553419581429965606066868282748763031432957794264856651531457891548322956420516820253593743214333173784008914376773582385774385478153120897456975710835493337652077660673360876074343028737149225397099075574435760692609842509730811886748636960120839761625013782132031317272685599907961665219164894743724118829799633671666697093363224065729815598885406028127598434557966656217924022721042234187093105634580333773111097154730001249219713923513606029706273220004962835795561040273623879476321874409719912308499569178624056780693446655273141924106808322800368268065871539362109023244818765692282627859005452649747277081165997417197159054611087282107653384016536646232376111654621955808271129567880690733359523463525352359660284403596409169033316618882148433685720583491493320936480659254095128765156982223173072544893320851305283185624556264780037017398915146314740839120830426863627778776075458335340587386807391683498951705089470535631470190888746885789227989844932594121725772888401423096954668444655300483324830517133300579958926414912745799131104892666165248329414935618698913124541931622670992555617583880708617890781290947744366629438128851900314848229195065113512819835091230319465127548436088735620979984826559149255200104650244794616407934268194011427674122805577499614232904554335526395525448196954017729699657758185654583305) (instOfNatNat (nat_lit 4105388847575728628100297522862203260921509951365593758704415790691217431035010670179197909254482695197125746575808303990903930208857114277582247250225237354052073881705664793148837482021058537920574427046600560272005182318403929921443935652163567627884822128646687614192040086785960799721886740620089323292762192569803320141065500079487173836492055920440771751720377179047421942140568069797430648352965062201796107824057453092340721098125283088652987302849041035625077989302418790069962584017998749345770253085899738188218006135868620333638985546902650605150737006803439017407699513323673385142430438974694104513781837304228040542330854322665302217549776982244349215654752264228705440854582879794552924989538068585167800312111899427892500506262650635853637177405019485952028590016675956657159303664045065336917537973186228874592484308619117784525809011194622233019971920879969262860887758826162509611701461329096519824539705351239340997973620327229951789923461861451105231031444427817066646311573927716991021394621052472936077814583677133713322085672700856633874006092989348967241856937996992042291569829087597982048494104194132892162370612735242640050155766129349854596713027349186581707631672958321981941960371988506191594244244164298570802993521573660553419581429965606066868282748763031432957794264856651531457891548322956420516820253593743214333173784008914376773582385774385478153120897456975710835493337652077660673360876074343028737149225397099075574435760692609842509730811886748636960120839761625013782132031317272685599907961665219164894743724118829799633671666697093363224065729815598885406028127598434557966656217924022721042234187093105634580333773111097154730001249219713923513606029706273220004962835795561040273623879476321874409719912308499569178624056780693446655273141924106808322800368268065871539362109023244818765692282627859005452649747277081165997417197159054611087282107653384016536646232376111654621955808271129567880690733359523463525352359660284403596409169033316618882148433685720583491493320936480659254095128765156982223173072544893320851305283185624556264780037017398915146314740839120830426863627778776075458335340587386807391683498951705089470535631470190888746885789227989844932594121725772888401423096954668444655300483324830517133300579958926414912745799131104892666165248329414935618698913124541931622670992555617583880708617890781290947744366629438128851900314848229195065113512819835091230319465127548436088735620979984826559149255200104650244794616407934268194011427674122805577499614232904554335526395525448196954017729699657758185654583305)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece671_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece671_q852_oai
