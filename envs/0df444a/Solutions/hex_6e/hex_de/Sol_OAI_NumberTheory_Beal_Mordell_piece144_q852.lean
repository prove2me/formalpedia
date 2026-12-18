-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece144_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:36.641807+00:00
-- url     : https://prove2.me/submissions/6f8fce76-ce7b-4545-93f8-3b436b25bca2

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
private theorem piece144_q852_oai : Chunk 3812235432 3812338860 :=
  certify 0x18ce3645f523b3f1a5c39605485626c1ae5a1c02532405ed0f35c9a0948c8fe8e025e564e4fd76acbb2c3016a65e0e5cea2f341e8a047fe02cab386119ef43006502eb44978ba8c1f81cff8244118fccf1a410005d4de56ee541549f81627d90fb9718785cfc05977d7900c67faa48ba4811f4bcc7eb60ec7ce0794d028c6204346d8eb26815c9a03a8be289e626a947bf02db530a0be0648661e8a04965fb227d83385c774134088534c5fe52ab2870be48128fe506f6b727614f45014c26dd9d67c9a127a06ae6951946861deda85240f84be29c8e2734e7604c55ea114f83e9610b24b028f1322a7b3319853f89204403332f7dabe905354702487a81e8b25195fa499204b9f6e606cd74c40dedbdb535071eca568604b5169e0e72e185dd040bae0689a1b8518b78628192c86f68b3a96136298cd028b50922ac111c2b5f81ffbd8c538ce9a3098452c0ceaab74f8007adffa080dbd2533d0be3fe1a51bff55027d7200ea756ad9b79ea699b32779f65cdf51c0a06850139985dada7e037ebf0bff9c01232dc954f00a547bb768351dc8439cf95705d1ce576cb02471dab5398479c85f814f09795c7db9165bed49032206fe9a69a5019d80ec4d637a78f71f98ef4902c3a4a13e8ff1ca39e180d18977a49785af9fea3dc3b6c081f887bca53d9f1c7edc50722b245dfcc73432c0c3b752487b875da61124e0154da7d67cf140cfd2004fe3c2a1097e03213a487b93b2965e6950d301d8e642549433769d3396e2490706becc461240c2b8cf125c7559d80752d58dca19f7354701ad034bc70d7432e3c03d8eb2045ae1d9387aeb43cf3f6f62196a9b02d8a6898a6813f55deeb0bad734de8fc2e34e679af4825ee1a204b5fe5ed0bf7742b8b140a4d885016eae912996f6050b6afc51c4815de3c49d277badef6627c85c9c7e3b148c91232c81b392ea2befea6cbea0c85feba4248b219310ba735aec3cbb7f825a0a1f6a19efc9e127bb1bca9aa6581c70a4bb472f0bb3be7e6bc57d7a65b891a481ced138c677551bd3d0275cdac09f731942bd9b3aab30a89f5a3343c0de1476ae3ad6e33ea85e09887ed197d2aae07461dfa0c5ea3da38c496ff1d4df53a793a8cde0836489e1683a832a9db4ea82e02c7fb5da6729a05c01edbcb204b33bc2182f543a13e25e81440dabb4f90a53fdb9b331d97f8fdaa877fec9c6f664ee05cdaa9fd2615ec771ce9096b36c0b7194974c17f865f5f8046c08dda5d849947000308d5d7b43766a04532a1226c439ab3d040bda82bf77ea03f69e81fb64e79d6f2e5133051c0e05153f9efaa98c5e81490bca387177e9becd6d575eb85572744fe519980486856d9251a2cdb4971f8dca8f4c0745850e1929f965d0e32d690a90b739123c70287f6622325e2d7cb82057d6b89dbacfea1188ebcf563cf730ed0b4e5ec7ec125d6c2bb4c8397f9a9891d132550323942b2ed7499977476b9720f3e1a136151c0aa4c50c8f1d394d1a0815cc057a2b2cc248b951c0d2cffce5ab965b27602e36a80def88287c9bcd3408b5e67d5f4533cb67860280d52e161b811045040501aa5c2c3702208a0815a72610a4ffda6212674da12f759646e39a5e4b66354d6c8ad94f5398ce39c4c575902722eb6f1a9125671ecba5c4e5a2e0e64cb3c1cf0327212397dea6deece1813ff31682eaa7a32a30c0d2de7d3d7ddd7246686076f21c4bf1ee805ab430216c47d774b36e69ed8a05219d7760ff1b01a59478c9dbc56c04c3f82ff26cbb2f2b5b54d6a3a111f36aca80fa3edb01b08d153061332a71faab50b87698638518b1402603b513b2398d6e044b6532b1c46c5459d4701eafd8be025f8783426380e8ec7ba7b1464b733d1c0909fb37d2554f69c80ea5482eab7ca77f6f51c096bd9a0e331c78c824d055acca9e262394b4e47cae3e22ab5867597f419eb3b2cd61deaa05719ff2fb9ac29f3aff1326e6c21c7dca1db8a0720977a968096a97fc300272d6bb23518a10a82033a367a2fe611dbfad4701ecb64458e9167b92b2380ccd335ac59632ccec0801428000f7fff27fff0800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3812235432) (instOfNatNat (nat_lit 3812235432))) (@OfNat.ofNat Nat (nat_lit 3812338860) (instOfNatNat (nat_lit 3812338860))) (@OfNat.ofNat Nat (nat_lit 38877373855129256841181744340961894869438494258316819699523724469006730667598853438489567357073404753995463948132227076329382053193724114170020738443147273452538163379554697081910636668902828416984487139045885783004791470960343230210939666339726526881834523928571735628987017474432189006297431548778862865104705177642854978868318405595455479250388975848067304591027244110864226159187424844431366552763527500488977938570312585315877290947215648880187402672188996270181864706388488281524126338843459497988520711859245201169742331727994826413788306510371398534888805595900867116936769820755062581985067833294169761769353288457298943837371347548250517819196252756453823496955149650425056622483865579206073877979807941498018112930449360002635771016567945051486541634120686604839262823911766737612456480227598268322724621952258820404503760739663113033198115353387656025626472828586317270500697544657081309583879423368766042988676172580798216030724092547453422078832756170256540765763537443376907734831179103855907641578034690581192351125212298516296471047271943678287367820973068951231325685388196555150997643353179579242729595549658861378521400061565249497059172613798548988986730758757153943555560808334786887034919519158332922852352404504881279878303906234024658413816425584294683875787573641807840280362211483310463094383404033471136937525658503255408339927467861201162642571272931082234643316121350285250560300396330864287350706568845914465005061224311337680130208178134530323873979147113698204675179345347713799235147065215680066538357314800821149875544578528588452940421435842376021833100235769908076952687958781552083114902014461788861132728650871953770738014197024352505556816264773474955241797116690748065555848208512175897758034302504689218789706972307147857678536288934562311507769417655583003381569673905754263588649884417056789888675892494017279289907072671659758370849770940868002953289166588309117014537987540468100423809931890898810022304702210701919256592718066339891051891387429829894958224772032619106129725620985949820119260151576684796761131939404156831139615044990755822439668547744642007706172053062102128329440627860949603525922199347609860076724693823093053985678072036652983522320224373572022365331006946293012629002154758914204975009427548854108535746979299858425937519173488849508081129136488081680985512897443222170005810538031000809971426482719456029763269011210880519308625622176589611943952852276604223479894905657316056573657183943843556405736722292349282977577877711762823365443397958910476579915500784128971835631034035540037366294034995487680085535850934299766941714243132910937831399758582531182363314268303664628658861946737819269844687415388642961689642803715088048711166399054278583201671120882929441960103086569623667916413855248114143107484464121421919392741582827135811673964534193036726847381484136109353107730017624631297807571575963927679051145038800836915441839208702154132234554698394602494426652198421124337424870753934328445446022997300936275737862212877987428630434004591216871129888849012020172014430753909281174592430028254582473902108882441256441787693131091264656818590030503275543917986667036599317889761156565395829833243639413154215338567370197162651832861288892594064602950548752957475180183115397900419756765498441666513017084981304767134243191475896452176871752186609405878197660044102185981676145729652022136784892613171312028091200284571386695374123472823256516893081323322462715577718765668442433287645619167814768091644095224042094270348992293521983555757256354689456392950113973647600617004126114316550144) (instOfNatNat (nat_lit 38877373855129256841181744340961894869438494258316819699523724469006730667598853438489567357073404753995463948132227076329382053193724114170020738443147273452538163379554697081910636668902828416984487139045885783004791470960343230210939666339726526881834523928571735628987017474432189006297431548778862865104705177642854978868318405595455479250388975848067304591027244110864226159187424844431366552763527500488977938570312585315877290947215648880187402672188996270181864706388488281524126338843459497988520711859245201169742331727994826413788306510371398534888805595900867116936769820755062581985067833294169761769353288457298943837371347548250517819196252756453823496955149650425056622483865579206073877979807941498018112930449360002635771016567945051486541634120686604839262823911766737612456480227598268322724621952258820404503760739663113033198115353387656025626472828586317270500697544657081309583879423368766042988676172580798216030724092547453422078832756170256540765763537443376907734831179103855907641578034690581192351125212298516296471047271943678287367820973068951231325685388196555150997643353179579242729595549658861378521400061565249497059172613798548988986730758757153943555560808334786887034919519158332922852352404504881279878303906234024658413816425584294683875787573641807840280362211483310463094383404033471136937525658503255408339927467861201162642571272931082234643316121350285250560300396330864287350706568845914465005061224311337680130208178134530323873979147113698204675179345347713799235147065215680066538357314800821149875544578528588452940421435842376021833100235769908076952687958781552083114902014461788861132728650871953770738014197024352505556816264773474955241797116690748065555848208512175897758034302504689218789706972307147857678536288934562311507769417655583003381569673905754263588649884417056789888675892494017279289907072671659758370849770940868002953289166588309117014537987540468100423809931890898810022304702210701919256592718066339891051891387429829894958224772032619106129725620985949820119260151576684796761131939404156831139615044990755822439668547744642007706172053062102128329440627860949603525922199347609860076724693823093053985678072036652983522320224373572022365331006946293012629002154758914204975009427548854108535746979299858425937519173488849508081129136488081680985512897443222170005810538031000809971426482719456029763269011210880519308625622176589611943952852276604223479894905657316056573657183943843556405736722292349282977577877711762823365443397958910476579915500784128971835631034035540037366294034995487680085535850934299766941714243132910937831399758582531182363314268303664628658861946737819269844687415388642961689642803715088048711166399054278583201671120882929441960103086569623667916413855248114143107484464121421919392741582827135811673964534193036726847381484136109353107730017624631297807571575963927679051145038800836915441839208702154132234554698394602494426652198421124337424870753934328445446022997300936275737862212877987428630434004591216871129888849012020172014430753909281174592430028254582473902108882441256441787693131091264656818590030503275543917986667036599317889761156565395829833243639413154215338567370197162651832861288892594064602950548752957475180183115397900419756765498441666513017084981304767134243191475896452176871752186609405878197660044102185981676145729652022136784892613171312028091200284571386695374123472823256516893081323322462715577718765668442433287645619167814768091644095224042094270348992293521983555757256354689456392950113973647600617004126114316550144)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece144_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece144_q852_oai
