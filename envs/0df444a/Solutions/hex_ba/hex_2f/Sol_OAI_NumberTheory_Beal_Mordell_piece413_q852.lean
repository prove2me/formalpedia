-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece413_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:38.232496+00:00
-- url     : https://prove2.me/submissions/14b54d46-01c9-4c6c-92e6-43a14849bd82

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
private theorem piece413_q852_oai : Chunk 15357229288 15360802372 :=
  certify 0x1800347fff88345e58a1a511aa80bd96005a33675f6508c4e2d1400fd65061c4339f1ec6e4806dec5a93386343635992c03ecbdd7895a329ee68b9605f31345c337d04d28a72408a0b30820588d6f07ce48110bc7a679c71498af372c0af3b1a308844a126358e0533c19e07eab76229792409702b2f5fa88508b7e280a28bf00cce9cfe22c1027b1699b12de0e657c6381e5728f8ae7ce6cc023e55000b4a02ebade281087f1a3b450debba70c09c506c597c8654e7da280f659680dc3ad0be1d0c0c7523c308d7624a9a080f2e15ac7cea4814cb0c09a3c1acd72e852904860776a2cb76f1de597bf0328ab6535371026d382040ef70be67b9c9e2cd673408cc2bc13c93181bde80facde7071f964e24fc037d3505256055d30cb5e6811003d9e924114f483fb2c02abf9fc2c3a7f4c9e815a10b494babe21914f1c089a5d91b96add691e813d6599c26af2728191c900eea6acf212847b9d8017f32c429ac643b903d40cb28cf710cdf1e18127823338f30bef66d0c0f3eefe67b28b75a816d81fd6ffd09fe95be4b3c0386cdd67d6ae6be1e8602431e9dd48057e7519294fd70307db2d87ad6aa771ed4dff7abd3651b2bc214b039359aa568ea8f50c8202ba7e23a3dd000b294718d3002582bec28f2541b7703e647b3386d0b8397490153772c6c3c6198ef58adbab80e47356e6125b2cbb40a2b74088926fd2ad8e00c16564bb73d2b8cf40ef264afcd17f0f4248606ef336e649b86ae6f4011a2acdfb1eed9e988d96064b72a86a838dee6cf1404f31f7396d4a752674126881c8676d563f1030db3c10767f2591813558a07527076dca14a4d03f0123af6ec69fd318c631379aa069a63f3a3e0388b6ed344a3b2cb4cd57cd09d9a07e1d0a63a1aa35183e72d293712e50a88e067640a7f80712ac8b040e1cb0a7e8ab7d150f4cbbfaf0b0bc5a4902092a2740458b127ab4d9107340571c332a2060374fd3b271b2b6ebabca7540ee232a6d24de7ca6910bacf828dbd0c9fe84e1305eedb8e2c388f6e9e02acf33e44e8aacba2043fab2bc60d9df81d1021fd595e306cefc0d56e3e8cdd1c559290e91a501367e59362133f1c1b9061a6045fae4e4696c98b6f3d4d4693a6a6df9cb589e7404d891de9efd0c516fe52580380b7711afbaccb2e240814da30df5d7819a01147e7ffe38ca391ec3033e85e28b3b8271fa44898937c0c9a7f0b9bf37c896940c61773c857fa2ef2ae6880171ad6e84228d7b17007b744671a5da181cfb0cfdba2d2cb412338a759e3ba76a2d065651db18ce711555cd9ef14f2b873925500410c907b972ef1b7e58bcb2874bc287158450339ad7e54187c1db81cd4628a1deb8e7b1baccd009fa0fba8e25d140ae181aacfd6a78784383a847dd05c26a98be18ec4682a00d49acc5774a1c7f805d1d13400059ee0644cb586b765fde7e625d056028dcd034bcf81c68bf3e23138a03d7a60f5067bd88bb037fe498c8e734839fd401a02186de9483387c605da8a932f433afd5cb05b0c3269e03303de6775b9ec368005a7fff7800597fff5f5d46b03351445293f7960451dc143e3aef6f005d7340f6a74ac584bfe19a4cb96023bcfb0547092aa60334b02ac463d0e3f104fbbfa6581c98cca6ab8a89a4decb2c0aee880e412aa2ffe25396011d0afaffb36a1b879140cb80b326443d13373f8e046594deb0b9039e2ad94b0033a4655da44cb69ebf9201fe5a49db23074d36f5cb033964d3f2798240abe99200a129b434d0bedecb432401929c4684d8c6a48538e06bca8317bc68dad2ad524021773116f0f10b8c778e03e1a1edb17c7a60074c7011fedb0ee600da1f2a6380270b2464345dec22a91c0800588003e7fffd7fff880003800018000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15357229288) (instOfNatNat (nat_lit 15357229288))) (@OfNat.ofNat Nat (nat_lit 15360802372) (instOfNatNat (nat_lit 15360802372))) (@OfNat.ofNat Nat (nat_lit 743393992837355770190427606202783008313717556322059890258167156741775078481236885683959167159226706291371658580797800999907013848615013344254218752484683265568126417701719665267467131435967237085709381352119049894124843439495141923217742000410427932158382684170283823816187088589553451686948222265746361821348949454829637597004872019557297506011464044428996991052422521188449534511557445515597439620691439169928442342940661263852984903604151276836904830269827502583842996766089882241861084609045413424908922601185814655402685834484059648415793041672388322908507593384125479694315962053255866405124401466676619373771823815112412580050522394325507414179694825105669873034374189430763637558074265564239292590240924649398730835377880943435927685876352041772715280923492826926909246174940418448623706630041654978086552603970764094059186455914074396946314155194570461511783866466205333484226663679331589756730970049032243333883476742434063113612029158724725826116501275057368349481569933624440369689676650296723058197518909842848601516918990498462538860569766591927873025261134429022491636033440632114954026597259821921204434436263285335013376089357846627086056826369947178953759767029918207639553146680880548427731744067977081147615216334075648400318125658662829667840111278632365345104781469270482111415295485026006057660309711299095986737669722399000390357844286830334266863882443047394150254159677481019037816496355651649498953301560135225713038673897963245583192450182705738274629492766930768149022540028341098568592749625778860177868840044018649730731725715925924670250791965331611799927942829836097365322715340131806198852569027649857678334761903832180395940842011376483808195709795290400100720336534984830580353972421659797496512644996153627274099922170792339126116165218279884726621919702367346854154318256923962423309899806477314569992044682304734819761971677327389787490352617109665490271771907986422445340431483124060040224699058603430165984349887887317430415680348510652184060682380056656457406489254145483810824890211500747182501169362675590912932786553048405594877856583440588302229485760847640975356003160171600958678561508750392726733075434870687694328811342182107771333836658304286101519472775218414567067448302396067820555059332656864542917083535374194859801539250648266212981072506275187316018860230454255565117075365216032537160320636172994454149764653002076926406021064306227381376133004702997110151095917275236846843303993564474475024104312441475010531154861381171697415371776218975878454293659025359881531872920861118288033545923842965803248142365121388675196200261981336494624736451069805888960184173460200549353523525943516437976356422445384307854501339881284185514861735218244527719100187613596734170299209565107136605226579654995787678531565921951278853897176957142660070623430801412157846035544899044438918304984271855370273819848789727664173244201449532131126061063655958817688619048553477590169039436555801575286346149685307560828341242407766296783182686278229674939602683087697873393091489052181155853366151265959508992034478795916101856528032023607142534725344556416456126589952277896939620820609157939290435236704243728359412264699580825277133818496516078390894498029578236544390796887232224106069424829211809939459) (instOfNatNat (nat_lit 743393992837355770190427606202783008313717556322059890258167156741775078481236885683959167159226706291371658580797800999907013848615013344254218752484683265568126417701719665267467131435967237085709381352119049894124843439495141923217742000410427932158382684170283823816187088589553451686948222265746361821348949454829637597004872019557297506011464044428996991052422521188449534511557445515597439620691439169928442342940661263852984903604151276836904830269827502583842996766089882241861084609045413424908922601185814655402685834484059648415793041672388322908507593384125479694315962053255866405124401466676619373771823815112412580050522394325507414179694825105669873034374189430763637558074265564239292590240924649398730835377880943435927685876352041772715280923492826926909246174940418448623706630041654978086552603970764094059186455914074396946314155194570461511783866466205333484226663679331589756730970049032243333883476742434063113612029158724725826116501275057368349481569933624440369689676650296723058197518909842848601516918990498462538860569766591927873025261134429022491636033440632114954026597259821921204434436263285335013376089357846627086056826369947178953759767029918207639553146680880548427731744067977081147615216334075648400318125658662829667840111278632365345104781469270482111415295485026006057660309711299095986737669722399000390357844286830334266863882443047394150254159677481019037816496355651649498953301560135225713038673897963245583192450182705738274629492766930768149022540028341098568592749625778860177868840044018649730731725715925924670250791965331611799927942829836097365322715340131806198852569027649857678334761903832180395940842011376483808195709795290400100720336534984830580353972421659797496512644996153627274099922170792339126116165218279884726621919702367346854154318256923962423309899806477314569992044682304734819761971677327389787490352617109665490271771907986422445340431483124060040224699058603430165984349887887317430415680348510652184060682380056656457406489254145483810824890211500747182501169362675590912932786553048405594877856583440588302229485760847640975356003160171600958678561508750392726733075434870687694328811342182107771333836658304286101519472775218414567067448302396067820555059332656864542917083535374194859801539250648266212981072506275187316018860230454255565117075365216032537160320636172994454149764653002076926406021064306227381376133004702997110151095917275236846843303993564474475024104312441475010531154861381171697415371776218975878454293659025359881531872920861118288033545923842965803248142365121388675196200261981336494624736451069805888960184173460200549353523525943516437976356422445384307854501339881284185514861735218244527719100187613596734170299209565107136605226579654995787678531565921951278853897176957142660070623430801412157846035544899044438918304984271855370273819848789727664173244201449532131126061063655958817688619048553477590169039436555801575286346149685307560828341242407766296783182686278229674939602683087697873393091489052181155853366151265959508992034478795916101856528032023607142534725344556416456126589952277896939620820609157939290435236704243728359412264699580825277133818496516078390894498029578236544390796887232224106069424829211809939459)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece413_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece413_q852_oai
