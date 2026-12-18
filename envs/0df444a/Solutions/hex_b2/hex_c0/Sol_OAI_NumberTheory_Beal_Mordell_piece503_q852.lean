-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece503_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:57.686183+00:00
-- url     : https://prove2.me/submissions/b75ba46a-fb00-42f4-8c88-8b1d042ade2c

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
private theorem piece503_q852_oai : Chunk 22829605844 22836699400 :=
  certify 0x3ab799d2286685707fb1c07dc5f8e2f09a705c66281e0f3c2e8a842552afc01e8c13f01b16164f948e013e483e6d529b3ef4c301768d1e93eb607ca918a07817dd097c730bb44af240a7983aa4ce1a4df39d8e060e6efdf9727072a26c7027504bed1bcac26e8e18100032fffdf3dbee147be4d046d4103583db7147a8b45850be581c4c768f5e5cba32bd02f89e9432f54f5c47c2380ea028cd7bdd3c24fc103eb71ff9088f094bbf8a010c40e4ff8bc9976edc70296b3b11370152590ad920208c260fd4dc90bebf03d7cb12cf5c522cc9f813c37b6dc52126b47b0c0cd9c6c1269ad2ec0ae28180826e7a63bb140bd036034645d6a7b0927a05a373360789dbf185f140be0101eb70f039d7600d4e1b5bc82c155130409e424d8ac35676dc608010834979c105ccb830c0e4a2db49931988c1298e00c87a2024874d1f0b314037c5230bca95e66c986069a3ed367c8fe7aefe92407d356df7af737eb87e072220e34dea13c7ed53240b7d21ee8ba0286a3f98e01fbba2769c10f620213240bb143e4364e767a018606d522d700b07493fadc7035e632118f1c5e4a283e580d09b7db072ce5126cb1c0b06488b0ca41940fe080c5226375eaf8d8945c501ffb33e9e95826d2c9d9201bf359c0c5bbc150a55240b39f7df63f2f2d0aace4805d590108a1b176c128c9003ecdb345ed2ffa81ab92001fd9be8ba684dfb3cf240cf4d8dda049c16bbb1b960186b45d31c12b0e011c70028ecf00ac5c7b429f8a01f16fd2872460180d72cb00ef9c177ae8ea8fac8489a00f2e8e74d78224274f140859ae6454f86487a10996040023bfff70ffedc69f2ea03c6106cb035f206cad4b3764a6b8a07d99af72680ea7a8fb140d763bbfa4d25710de81c9a059a128ee85ef871c02b56bdc102ecf5c56081e68833008fbf6c1250c0dd312bcfabf40477ee281b46a5e3375198dde4103400d6e0509ef39a0b8a0751871c05b42a3a882c703994c37cd534f88087992008d3adfc7d61978725324027993713cbe98aa5fee48026ba9c16b13ee006be72c00ba02c5b35bbd71d0a8e060cce910926da6ec6197340313328060a41d4492a248100094ffff71e1655df361f091ebebcd034a45e9dcadad6da8d865812f169400bc8d42a29072c0b8a38f7a7adf39346a281ac94efd36bc970550672c06f3c9419e6c3ab71e080d8b4bd557216d4e3a31c0c25578a1fb557bd8b8e481c1611a361b1f6df5e71c0deb5835be18754849860679f6f2f9cca78798dc700e1b1040650de1c17820774237fbd44cc26ff040d331fb66967a46dd428e06a1e097d793dcf8e0dc703f3e03eede805fe2d38a044f4703e59b4d643ef140c73f04b79d35431bbb8e0543867e599f697802f140d51516ee76ee63e9a78e065884ca8253f4fb64b7240a599f4183c025328918e02b5a37328e66364633b24062af1f516c23cd57c7a4813a0d3f4ea58252fdaf32c03f8ccefd849bc3f37e020e24eaff8a495f3ac303318843d292b3c843d425811c81dbd60ce6480e95b2c0a2b54fbbdafebcf5db8e01919743b4e23b58a89bcb02001360002d3e9dd854b53e4b4b65920664f48a97956122662ff340e8ce34d65431a34726e4818fd7c08830701bbea71c080050800417fff17ffeb80003800018000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22829605844) (instOfNatNat (nat_lit 22829605844))) (@OfNat.ofNat Nat (nat_lit 22836699400) (instOfNatNat (nat_lit 22836699400))) (@OfNat.ofNat Nat (nat_lit 341290472446546112945800464978153569297397123676037819169039971901219541068087159710784910566275998707455676506199451491059351244775483114335588625980687442301101241201689510771639845049179681764175160369832470662772236434549608713708350909614247080206084981114937339822810549679896748568393342635811533825913349759141340118966466030866396952382235719314308184475336774443964796361972565768591927880448534435520775429493103289796406305163894187608935807675593549285516600718177096388295535080477112851029451363870444880478105000926404899717724027854990687169767199255876188602146686168620233039013387375833501751719966572328193570998888728999570393883849372773889293029455119992511923815332558632364757190498473911810901404561078995599957922589241921598601991229462024537993204850540352347889080344915756385969188672082195036518571143002352336787705158068531696014123355230494565045389488174670261614825223074473347311706948113622889784185718161088856645748506664381200038729930268128491020515589741756623126235063982360064221048052202645236344973081823850498460738829984914003313244868408667050164541177045894004501638094629938013586536870949760553064613177780533124632380541766234738722423211301045080992725384681002830164046410247439505025254130453236878419291424704806366892152109757897690294823589193823816887329331341937920326154349816047718518810588331138180470123872894605269254550151854816853150677366802526412351866760183644885429748434012888247572052573966655480866076865264249627444385651813415668025503951920566969110554056751107750641061238841463658243905861410723446332461924646156372783613777354622307455343662873745785409937213023140065476711031555976789598824181513585365297917636867598453595917976806547354661376519698465960360081003882910172161399965629649243106972095645087713124118829058667581424416164207926203670962527675658546859005943036874722941613498001168641908907940351499987027404546209692386966318260087774715006966315957721865024463143769601341526694737034231455297913115346196760196126271132687266278968263355121395771295603798348972731847502416975815579448300244428131795962729228128281926000926402782131938840765537866792661488961819743638973533269404076452764227102480405338025315879813240413320960321853640404670543389632794022189387678490976299497699069390050952218266582198745683272529643123101512458706247052455166316358530703403162181079574216778835020600890414032635962583407955822458710491978459998842934063252636645918650045799620031713772751261807934529714036837511609309002327813977054101929057189056772230055187565197572917951898282520924910013049487290767310398966204767236229557795647169018980756689463932894197183967379050120325274364423332558195918602728215451107557784809098241205114636885555642293194693515282358882386917961851254876563286079395272695847052068005951573085056558632363704474568029110277) (instOfNatNat (nat_lit 341290472446546112945800464978153569297397123676037819169039971901219541068087159710784910566275998707455676506199451491059351244775483114335588625980687442301101241201689510771639845049179681764175160369832470662772236434549608713708350909614247080206084981114937339822810549679896748568393342635811533825913349759141340118966466030866396952382235719314308184475336774443964796361972565768591927880448534435520775429493103289796406305163894187608935807675593549285516600718177096388295535080477112851029451363870444880478105000926404899717724027854990687169767199255876188602146686168620233039013387375833501751719966572328193570998888728999570393883849372773889293029455119992511923815332558632364757190498473911810901404561078995599957922589241921598601991229462024537993204850540352347889080344915756385969188672082195036518571143002352336787705158068531696014123355230494565045389488174670261614825223074473347311706948113622889784185718161088856645748506664381200038729930268128491020515589741756623126235063982360064221048052202645236344973081823850498460738829984914003313244868408667050164541177045894004501638094629938013586536870949760553064613177780533124632380541766234738722423211301045080992725384681002830164046410247439505025254130453236878419291424704806366892152109757897690294823589193823816887329331341937920326154349816047718518810588331138180470123872894605269254550151854816853150677366802526412351866760183644885429748434012888247572052573966655480866076865264249627444385651813415668025503951920566969110554056751107750641061238841463658243905861410723446332461924646156372783613777354622307455343662873745785409937213023140065476711031555976789598824181513585365297917636867598453595917976806547354661376519698465960360081003882910172161399965629649243106972095645087713124118829058667581424416164207926203670962527675658546859005943036874722941613498001168641908907940351499987027404546209692386966318260087774715006966315957721865024463143769601341526694737034231455297913115346196760196126271132687266278968263355121395771295603798348972731847502416975815579448300244428131795962729228128281926000926402782131938840765537866792661488961819743638973533269404076452764227102480405338025315879813240413320960321853640404670543389632794022189387678490976299497699069390050952218266582198745683272529643123101512458706247052455166316358530703403162181079574216778835020600890414032635962583407955822458710491978459998842934063252636645918650045799620031713772751261807934529714036837511609309002327813977054101929057189056772230055187565197572917951898282520924910013049487290767310398966204767236229557795647169018980756689463932894197183967379050120325274364423332558195918602728215451107557784809098241205114636885555642293194693515282358882386917961851254876563286079395272695847052068005951573085056558632363704474568029110277)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece503_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece503_q852_oai
