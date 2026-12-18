-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece364_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:56.675956+00:00
-- url     : https://prove2.me/submissions/c514d041-4834-47e4-baf9-3006c77c4282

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
private theorem piece364_q852_oai : Chunk 11617349224 11618272860 :=
  certify 0x2449e806219a3b4d4c8c901acab365e26c3a15df80043959f52b9d0a9850c90001aa51d47a3501bf5a380e999b5f27dc6935021cfac65460138096523815fa0bbbcb5d996390127dc4843aa7926489158222d80f27e10cc84d4870ebf38bec1da1122f680d65f0c9b600b6574cf6526f2b6fc6f3eef85a05c22f1f806117e56d5073dd99d4c465502aacbe6c84570c69e9ff1186b2b4763914bc4b01f47f3a8b2b4d017782058c48c6bcc9d06bec247010421489622fd3ed1f808412642b59c9db9f619d94c00207ec7e0ab2465cbe42b82f69eb592bf7140fa6a578ddb5899776017220ded835ebf0d7fbecf00844c22b6070d596e4be06e91b70cd5c69044d01a97e51bfd2fae076218064940f94fd5aeb79186a6459009cd0ec6372623871f0edce75343b9e63855c4b008fd51d2d80e176ad15a1a743fe76bdfe249021a13febf7825af51f804292935081c5feb3b576510080e63ae4ec51bb3970d255db9f7ffd1140672e1a4abb73efffa2280459612fc020c44eec060601cf8635308d9c2d36606003e723c206a6c4313b8db261a23c885092004ced24126dfc1a4ff0ed885b01f965ccb9ef1db071f9bef6972da711f60f71c853005806f75ed644196a7312c366d57fc39572f73c0ad7c2871683f5a315f8e00efc9d33fe357757385ca3d7001c1b2a8f70acc5b741fc1cebfd1c8119106995100a91bb71f9339767b672df58c54e48f1a564d004fc920c3f669748daa38089dae0f96e20cdd2fc00859a2f21a7e486e01928bd16e46e74e567124530135d186c2f48ba69b9dadb6dcd0598c8944d0d440d1366f0156255893655d98884d041a4f1401ebe9e19c54d49c5901f3b5145187bf006eb2522c411ed13eb69840bcc697712403a03d57d4a69468dde24802f3a333b4f7cfe3441034a1a7e68bf7ca87201740fd4d2e7687e72572115403db4636c6225865d0f0a1a3d256fb1ea62074530078f2b3b6121568159ea7a616591223f4c4d012f4c4d77678597061249bd2ca477bc8c470052cdcc2421352513bfe5a5c03042fc4503a897860d4e64d45eb31deb1bdf69d89316c02b503ed6c96fd86dd87d16d7071e5060283014180a0c05060283014180a0c05060283014180a0c0505e283014166a0c05055c001c40002579311031e304ebc6652405fe7ee5e6d759579d78e041cef673fb57d0a5cdfcb017fde0a54ffb2b196ca38167ff69c5ff2092c2fc0354eac0d999a40416f8e01ec8c29a8845a20e5c300ed05e68349b710e821810bb80e1ef0657648bc502c223207dec1a6d826180f44061cdfaac79d5d0c00284a203f765a271e8088e3b27f9f151f591834d03833980cdb9c0f455f81f04aea73b55f59062749031a91fb9e0a9663b7a055dbd3fece6248d40cecb87b98f5d120f1e2807b680c4ff11da7a0ac501463d0b31794848c7e2b9cc6d8079d6f8b1b99322eebe8b4888c43a19d8803978d99c7619c2b69cc90037a455d5e9b6c379f807a20495599b21b21252d510225126a472f33d69cf4e48105ad922ae08fc703350d5ab41495c845f81f9eb5d0a49255898801cd0229c2abdae447ba5a08a01c59d0592e3f5991748cc4adb02c5e8b6f9ae975f9d7e515a13b0da73dda49f1c0a886afd2f487186b82daadd12fb414ce7c50120bfb7abdb386201d86f6adadf9d11be7ffb954035b913e4cd18ada7670322f3ed1e6f7ffd0c02cf5b4acf8cd660488c58048a061ae8f0c031aaed8b188e932a87034bab6012bdf852f4c10af3af428d650269ef9aac6fb9207dc97c7fa48a2d7df8fab65c387f7efc8e0527ba546cf726ed93f00b62555ce124d7ec0b5a39aa060b9ffeb3dd7aed8b331669e4ce3059a2149a06e21b9c8b7ea2f8008380009800048000180003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11617349224) (instOfNatNat (nat_lit 11617349224))) (@OfNat.ofNat Nat (nat_lit 11618272860) (instOfNatNat (nat_lit 11618272860))) (@OfNat.ofNat Nat (nat_lit 1358827517727431931595561909350158916125927982522262031872940313334082277354849763267835727320645520402783529814549495613875359256269307139026010055876955427846766939155542304584081519126199586618935429182191369309930753010566294437934386651017472556459314885553150549739780860346476647621914267969343126137898378821072344079727526786183432544056962729848671473661465932420334674749213496009553147525974491004719496649367797462137677012434780064994093055108564232938920204573991436738976722079715237068975237023956496527031341373528387675837507882360757980412402395217620988270568109302530429132003471220890103637898254993537716699543345566903167059475806476254473147310649968519534917791910277514207639490551056142300237093309386536499818862433880619522380812964922884102641609604872614195799080956942112154781080395821479479725102530731907317502449209823908789933781005337682892031359591074635814364172704385276103918917655046552693058988788834637644765924223078389246758769575998603766354012634735096804865543832429420540349531688584856479697238413530610958826546988704218077088093932717375024580343079591852154298304956033734947999147926947739053374479567845035269700123829394352107255430407033691370722617842796214902456359166561069835654423846299666984686323562155901706969395107327467638402481994311173842921560490441012135924584117287476045235718709080978573833820899710742540799547017003627143761581473016208531716703453995250341608011362484547735092359259497595901690509523174573926595724970648866875171799643744961013714852729790471206556636610254163781115678082714075544926400077487830697872271235720433876402410850585239062948124690981428055960759310609248555464138179712144465665755639131623759919614539559812201999429262246866353530995413059078905815295272396043281346732001659449920803113948795780593314762519374739410900047024154273981834476042529800542415535756274180494181198053032174001986138046666292559998240182855048416131810117842690176983492445771417518324611066958002091894079582884961518111417511209530380712651008806543591306256033704696796300350357475525134756952085725290943852735165409631984870253554358561840076935202246656469788165835758895990174085565922369764681677230452818552081374082164858497324399843326167061154478110880170157707777970153097476282682599228365559626921459950831255774943720648418882908476941601030948670103416546546178858614268140576282273744891360406022382376884589019786169282615360660302676911229324037261037905826215290994919233405861925873734542428524683779601357952873396540062687930140548540885223804322087061811889881277398669409587509260048005636941263874106037926667362230009282666814422382735681039100467494295678614318867997815221939739889001978424056924174952160820434855915360764242415134654937491481234448468272181536674253472836540974971211732633988048101763549068090291211961853344392335174609672721710263414030856251581913652140319604645613838508886175061386495261482726738042845950425809139756526888599096987446105840208402453895203480946378312041633890468490489693498691923043174934031977624933461184578945230221606908779143712896801965039562979496288878091940428230482012960783035561509905593222236107410249875362283704030594028684546735567693215848560832280564428477163953591508785481383938) (instOfNatNat (nat_lit 1358827517727431931595561909350158916125927982522262031872940313334082277354849763267835727320645520402783529814549495613875359256269307139026010055876955427846766939155542304584081519126199586618935429182191369309930753010566294437934386651017472556459314885553150549739780860346476647621914267969343126137898378821072344079727526786183432544056962729848671473661465932420334674749213496009553147525974491004719496649367797462137677012434780064994093055108564232938920204573991436738976722079715237068975237023956496527031341373528387675837507882360757980412402395217620988270568109302530429132003471220890103637898254993537716699543345566903167059475806476254473147310649968519534917791910277514207639490551056142300237093309386536499818862433880619522380812964922884102641609604872614195799080956942112154781080395821479479725102530731907317502449209823908789933781005337682892031359591074635814364172704385276103918917655046552693058988788834637644765924223078389246758769575998603766354012634735096804865543832429420540349531688584856479697238413530610958826546988704218077088093932717375024580343079591852154298304956033734947999147926947739053374479567845035269700123829394352107255430407033691370722617842796214902456359166561069835654423846299666984686323562155901706969395107327467638402481994311173842921560490441012135924584117287476045235718709080978573833820899710742540799547017003627143761581473016208531716703453995250341608011362484547735092359259497595901690509523174573926595724970648866875171799643744961013714852729790471206556636610254163781115678082714075544926400077487830697872271235720433876402410850585239062948124690981428055960759310609248555464138179712144465665755639131623759919614539559812201999429262246866353530995413059078905815295272396043281346732001659449920803113948795780593314762519374739410900047024154273981834476042529800542415535756274180494181198053032174001986138046666292559998240182855048416131810117842690176983492445771417518324611066958002091894079582884961518111417511209530380712651008806543591306256033704696796300350357475525134756952085725290943852735165409631984870253554358561840076935202246656469788165835758895990174085565922369764681677230452818552081374082164858497324399843326167061154478110880170157707777970153097476282682599228365559626921459950831255774943720648418882908476941601030948670103416546546178858614268140576282273744891360406022382376884589019786169282615360660302676911229324037261037905826215290994919233405861925873734542428524683779601357952873396540062687930140548540885223804322087061811889881277398669409587509260048005636941263874106037926667362230009282666814422382735681039100467494295678614318867997815221939739889001978424056924174952160820434855915360764242415134654937491481234448468272181536674253472836540974971211732633988048101763549068090291211961853344392335174609672721710263414030856251581913652140319604645613838508886175061386495261482726738042845950425809139756526888599096987446105840208402453895203480946378312041633890468490489693498691923043174934031977624933461184578945230221606908779143712896801965039562979496288878091940428230482012960783035561509905593222236107410249875362283704030594028684546735567693215848560832280564428477163953591508785481383938)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece364_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece364_q852_oai
