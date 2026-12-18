-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece730_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:50:36.702731+00:00
-- url     : https://prove2.me/submissions/6bd4e605-01d4-4240-b495-0a374fbb5c10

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
private theorem piece730_q852_oai : Chunk 45816501960 45859763332 :=
  certify 0x21e2f04ef64763e24531c03cba2730b1b03af86b99605fbc7c912ed71086704017809a9ce36b25a3a5648033b49a2bc44ad2ac66c9020da44178fc421fea1a381867e990870206a5982c90393b12fb5c5074e847a3804efbd1e8a803f7aad71c08001f8000f800278000e56335a45d286ca1861796022b8990d87793363844cb004a348f9e8fa4ee75bf920340f3fdcb28ed76234301e4ad3fd56f3892c37e38076fbcf8f52bdca8d2ac902aded85798a3a2b65820762dfc650467839cf403f281e218649ca70062808cd922d67bef2b6f30c037f8a9288318e6368e281f6f8455b4ac0005470c01a05e05dcdd21d28d8604001440006c0014c0006604f5ac18de296f6d6b24011feb422c6e96535cb8e03abdc46db60c71a0d8b240b1c34833e60c3d17600565d48947b8cf403f1403c91f054a04bbef77e017c40f94082953ae0cc701418075c013cecaaa0af2fc0081cbdeee6c6d12bf8607d9f170de0c2f9a750402fc378e8a6e64e1de805501343a4d4ba4dc02719595cb2b9d9c0e019606564900f0f5a43d0b04002fa29138f0cbc7810da68100053000150005100013ab11dbb4cac2c99144500dbde071d0dcd0eba58a028d13dd9400b5fcbb00d77baf41094b44dbd6381ac1bc8de0728ef06b0c077f5a5eefcbaa3dac78e078f10b45029575f5f0402b88f1a83a248915362803e3774cfc485e75e7c501a1cbd809a4aeecc6618049d9234a43a126e0f0c0506000008eb486fb04fef4034e5db6b2295a57430648001627ee4cd787c6830c903f7820ac5df30f85d8064aa2fa950dfa2306532c020d85a4cc174936e0400144000440013c0003f7f91de6cadb1c967c30186217783f09c21c22c9203d3640b06973e916183cb007872e214026c8b046181bb4a7af959094ffafc0315ff4fd80e0c7892628014dd34df2fbc9b76691c08d95d638927b8950ce281a02b710a8008d5a270c0c77429945419216588606c96d9f2f1735d66f40f11339c3857516a4d62806dcd2ab95b94db4afc0314402ae41ee2e191e9960168231242393596e40e14546ea20629c836ce4818cf9d941b6baa9b900af37379ee595246e58920283014181337099c230a0d0da1c500ed83ae7b08f9c389b2f678036d77fc9ab4e36b8fa0009a0001600096000131bdb6a9dd427dc77a12581b325770c8e93ea6a0c50260ca1f8d565b17d675920771efabc3cb81fbf564700fb25b1fa8cbc773e0792068c37714ebfba3d82c30210280b07300ade0ab6380752b24f101eca01cdc50150075954891b98f7e181ced0aa7a184ea673f0c0ec3d9c81f7d0a2b87e0168422eb018989aa30402562f80772deb7a385d9601fc1d9e21068e1dfd1fcb0074beba8894b14267a00dbf785c67643620e0c70035badf34a7ae4a1d80ca9fe0dffa2ebd1e3b0cd00d0d447da238a9a62403c4fdba00d404159f1257ab6fe000920000e0008e0000972e83d6ea4002d10fe380399ac211e130daad8bb2c02156657309e7601a17e4808f597c08cbd4cc38fcc9015f5af3c4f7fcb9d8e180d2ea861d4901d9b9b7c9033b99c364386c5476e1811cf31252101c4c64a71c08f0fbcb64226e3c2608160c5f03cdcf53e3850c080021800138000f8000180006800048000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 45816501960) (instOfNatNat (nat_lit 45816501960))) (@OfNat.ofNat Nat (nat_lit 45859763332) (instOfNatNat (nat_lit 45859763332))) (@OfNat.ofNat Nat (nat_lit 155376658614304192532865084182723004974236130815930923374190167257025469369127409606198170338853342923612728797839426849586290361574648243476204714168001990508801445240079325734782909087901323047162500614961577408357769523092475256108149756618168395870829137607856234763852729169757492933605862058275656485067938916041949308903613267421674066538854660934860743436692529696744970355831097550537868361465756820638621964094779812080773975152488882122156611719807908480444753445747156988578933513221751816161791985812800965091526287568878176540261188173757308132099027876689494348771795751842176180909578040535016718727805188827078809224107123213440705904813242324593273664713626494790495841156752073180434736074260857779413764756178210478761008040293194888199100790028447498545759145063660247435534555053798920226652591572643691317899132467538772584724253697780762797741920755738756157649234434102655437381478220854878975119138374302619701241905124458501405577446950008347596095909968995951468818475875288762007591296284346775927897720918302078606059220599302562540946108652504264876336673964824405879070345274145950667312593097327894016605591076710310382487329893102184332457636663213171313079454601388205688850559009924191729919300802928447694880742422672346055674503255896590776222745132699468083094149925730771778742774403099343735495329258745587211027765554094520006859834873713600859495103360706863540725522093234948574097785510537222687135101722523080011944470256790572280375794081366360882454323700099791074857057779060125455091025186243980235778926338431764693081587169258939492762495986733107957678325515500530930649451132960613325176720254404620614884593611641452846882286791651074738806650425951231710696164010272665573117622657324932194764011904928074303395539913097200267082686736035654835696090250184435754109101588097050211027085753365823615724813407452189615212280252743874934038460562978152839619315671726208280075246909056960129485245403336931503730565620451319920194910771170292835075768847604018723656592840175166082136626357250049947825076631069074879661634208434186274240313292463131414720930713237501770832878477251440069674509760816025295603107275107245321810668777167440633443723353704584579688858514175651141494456294516292280257206915728676243168218205958089894696866716378083514240693113781659076227410798410419691529250796820063322846951093888835545614331114487683109483427154202447975407429254827687539253813400009008248100389860336996679598145781749092407490338975634837175104077511929044900802490222035643595689680203864507238722368477695350492481976250978832239317033392640763606568102304029247033794553909160533066452455729906051659820578535152615540617072204430068391777135082084495364598088755583891614416105195737038944752134080476899543424313972181169287622266354347217797133778686207066123) (instOfNatNat (nat_lit 155376658614304192532865084182723004974236130815930923374190167257025469369127409606198170338853342923612728797839426849586290361574648243476204714168001990508801445240079325734782909087901323047162500614961577408357769523092475256108149756618168395870829137607856234763852729169757492933605862058275656485067938916041949308903613267421674066538854660934860743436692529696744970355831097550537868361465756820638621964094779812080773975152488882122156611719807908480444753445747156988578933513221751816161791985812800965091526287568878176540261188173757308132099027876689494348771795751842176180909578040535016718727805188827078809224107123213440705904813242324593273664713626494790495841156752073180434736074260857779413764756178210478761008040293194888199100790028447498545759145063660247435534555053798920226652591572643691317899132467538772584724253697780762797741920755738756157649234434102655437381478220854878975119138374302619701241905124458501405577446950008347596095909968995951468818475875288762007591296284346775927897720918302078606059220599302562540946108652504264876336673964824405879070345274145950667312593097327894016605591076710310382487329893102184332457636663213171313079454601388205688850559009924191729919300802928447694880742422672346055674503255896590776222745132699468083094149925730771778742774403099343735495329258745587211027765554094520006859834873713600859495103360706863540725522093234948574097785510537222687135101722523080011944470256790572280375794081366360882454323700099791074857057779060125455091025186243980235778926338431764693081587169258939492762495986733107957678325515500530930649451132960613325176720254404620614884593611641452846882286791651074738806650425951231710696164010272665573117622657324932194764011904928074303395539913097200267082686736035654835696090250184435754109101588097050211027085753365823615724813407452189615212280252743874934038460562978152839619315671726208280075246909056960129485245403336931503730565620451319920194910771170292835075768847604018723656592840175166082136626357250049947825076631069074879661634208434186274240313292463131414720930713237501770832878477251440069674509760816025295603107275107245321810668777167440633443723353704584579688858514175651141494456294516292280257206915728676243168218205958089894696866716378083514240693113781659076227410798410419691529250796820063322846951093888835545614331114487683109483427154202447975407429254827687539253813400009008248100389860336996679598145781749092407490338975634837175104077511929044900802490222035643595689680203864507238722368477695350492481976250978832239317033392640763606568102304029247033794553909160533066452455729906051659820578535152615540617072204430068391777135082084495364598088755583891614416105195737038944752134080476899543424313972181169287622266354347217797133778686207066123)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece730_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece730_q852_oai
