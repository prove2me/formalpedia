-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece395_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:55.283827+00:00
-- url     : https://prove2.me/submissions/43687240-ce40-47ef-9762-447e685e237a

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
private theorem piece395_q852_oai : Chunk 15202143520 15206839848 :=
  certify 0x38ee628274d6f3ba9e4c90099370251b92238c5f819e644a67e2f9c40a5c72c0e4f1846b18b7f416f8603fffebfffcc002f3fffcfdcbde8b1136cbf869b2407656213fe7593d7f92a2681e67a7715eefc102dbb32c04055ba5d25fbefbca16481aed9c544e400bbccf1c9019fbaaa2529cda3eb663812eb35939c55e5a9b5eb2c0c9ab04b5853ece747ef9607cba8da7f3cf52934372402619b3bda3ce9d9f3e648129c98d50bee5e64f954903a2844e9f80bca77f9b9200d519a8d29f905377dc700869659d200cf1c29f8a05b5e65cf5336e02e253240b7cfa57c95acca2af16480f4467f01bfffd51e8b1c0c001b43b260ecada78601fe0cd4fb80e39298e3240aef753f149749a4b318e06c7af76de6e2e57295c702ca3db40590570bada180ea4f97889b4d500bc1032837b96b19623a43de381137aafd0f2b62116eb1c0fc023d6f142cc90cb86010776d0ab485c49bbf00ffd0a45e00fdba5738a05263fdc9f84461d729140f08b106d4dd047ae28605e78e33a93ceb410cc3021bc539550cfe233b8204a135fc825ae36d403246cc1b9fc17cdde81c3f25ffd227e19b4c10283f18c895fa56d75820786f8e7d17743ed126ccb033c49b4d4296345b81673ecdcf461bb1be1044d03a6038ae038ec6f45f80547ee5a818a303d2fc0a108df4d9c70310a328e068d2d8c5347d861fbf013283f59550d6dd720195180599449ce34a85240c9fd9f23c8ba4f5c81b9406e262e0714b901bd46ede49642bd7f6180378e8ff95abb3bb902fbb98391232a2a14d638012fea31793ea7b50132406501132d911c44bf5eb814bbb660ae7be2eb8fb4513efe24456aa4b58a0195bb50eb7dbec40a1d2ec5a1c4ae65881e4807b64ba7f53f4cce8c697f4c0ca10be1204a9506dee2a8d41b28d6cd5ea8ccb005b0804266c9f2457a020e21cd23f91b90e2dc700e4ecea69d5efbfa7f9b9a206367915d5abc6c3af2ca0557e4b8969fd6e481d18420cfff0ed7b903a19b6e2a665ed47598a041c079b330f84195f040d9092d00eb95e04e048a4eadaa7082393c3a592db664bad0121059f73582d52dbee78039e2a3040f595b4ef8181c0c0dcf529632d71cb6cf8606d3c1e23caa5bef41a5ae4d79fcd4a1c88616196ea6545f6ac1c7824282425712867b2d702d6b1f25d09dfd69f5f1b039a99dc02c22a22e157867c5dd89a244a63b0eabb5a82295d8359ea16f1f59340efe3c71070208cdc7a5baf43485cb7291efc0df7028640de52b842fca28daea6fff82689bfb51f0c19b4e883cae1313cd0406ee89db20765e82d2d7cee12e3fb09770659f138bdc808ac63ae9e7d4ea7dfc503306f0c400e456f5d8184cc8405110fbda5071c0a41239b9b98c61a80f673442435aef8aec0ce7a6d19883e763abb8e01da3cb5c01cd9a86f4064ac5db375b6a4f7604260c2e45e908f7e171402f6e16882a71edd5e81808b8c0d2834a56ec03ee35c148f953d419628080c0db76ce09c720f826238e07116043839b5a01bb0189b653e12a55a9b81349b639736f4e869dc5003bd22ace8fe709dd802e9efbaab861c52ec07b5a767a48a1007c6d8e06d1825036c402b20f40215b3ca03f4823dc81000beffff1000c0fffee030b732a48411d2eaac901f22696a2702db4770a9204e49fc844fc51fe480d240800618004e7fff97fff380002800008000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15202143520) (instOfNatNat (nat_lit 15202143520))) (@OfNat.ofNat Nat (nat_lit 15206839848) (instOfNatNat (nat_lit 15206839848))) (@OfNat.ofNat Nat (nat_lit 557581309116783490037088763339795802890218899709663214174692721301334813904757840284028072676379983480291918467677992687138156028829101233822236860885775658109431259819856051484336476342220014621506540811623216429530847440727583373118949948812572971048847964894800973042700279465824834059073640521775301885326296705088081191759870961851035885287189916227215805332811896788914492571328432683063427478969344223773197719737784368584752844644087350367542232879782575388333788442598924818993108909510488755653377019977250594568488713602067817036587361572692688870422308818731671095748059308299765220839016689700803243552792828684513162448568859348379327537603008257081990472070526591336026795168960192147348976101767153822765908559919410181698551469586833078978028127260390870276248862761136286466124559765326200832147939650708989511698581326853200178238345113241208144358849253727946023219325937709228820596483651741192810864086337717974097607336879691709517339881899906641119313424734540485173230832446577228552510756442753340171851116530462432831064145836356031215044834570350453440198441588150768431500615423922334723725496589615744374365407295296034358853929904918326899213180810313885099878930925360430673484969465639061735263369773457529011188653211436976954630797700501362304019342326476885563198762015640152449607909874820647162036332127589483699206882544548292316825316163918676006438712799031116757428191296474605397882663551781106131096071612452735008934851126472787027562973354372118935514408736603510938480714733471757432690390455011842047639582108462494234809554601885288216899832838188623117445421263910843938083075084809078827401400040300029287764354700643629200357703477516850817602831487042460289793660113094640870680772097704559337344540888122272492860946800585523499144541713458490232957037295616462342679569256212854677393557857736016190699435820096104381699895053792482558300590804145969411241466238236446035044287596308729268040001061745810730760102445477360873017300727005229510969694541806369904684530528727986136253576752683196580139828189550628057146225746795711823088612069142090831101914257198293890280722639770348226196595429369494037156427675626075185393735734967217735216242002038843994562186620898118836387016288523972516238132384227425674538295352302686465646891209307174359751097305420116510071353085733320236467616988670013972278046359061928257824174452366961139225018016897407547872626201488750323219206900594880631018377158817600639964366421822509370884116142017895175491042078931818623242734243841132447188145981334923389397775499167379348196882058275595794077986737872668382229912845683226969314837448128888898760044033943856945260529612435652886833233229243352383288659346325328119823421779987021363283427849128474573483310709528563787940118808451505333079820834966633226661044159942827133193419138367668141750261609837871842656887173920824700404934546609610349055296097405975947378691) (instOfNatNat (nat_lit 557581309116783490037088763339795802890218899709663214174692721301334813904757840284028072676379983480291918467677992687138156028829101233822236860885775658109431259819856051484336476342220014621506540811623216429530847440727583373118949948812572971048847964894800973042700279465824834059073640521775301885326296705088081191759870961851035885287189916227215805332811896788914492571328432683063427478969344223773197719737784368584752844644087350367542232879782575388333788442598924818993108909510488755653377019977250594568488713602067817036587361572692688870422308818731671095748059308299765220839016689700803243552792828684513162448568859348379327537603008257081990472070526591336026795168960192147348976101767153822765908559919410181698551469586833078978028127260390870276248862761136286466124559765326200832147939650708989511698581326853200178238345113241208144358849253727946023219325937709228820596483651741192810864086337717974097607336879691709517339881899906641119313424734540485173230832446577228552510756442753340171851116530462432831064145836356031215044834570350453440198441588150768431500615423922334723725496589615744374365407295296034358853929904918326899213180810313885099878930925360430673484969465639061735263369773457529011188653211436976954630797700501362304019342326476885563198762015640152449607909874820647162036332127589483699206882544548292316825316163918676006438712799031116757428191296474605397882663551781106131096071612452735008934851126472787027562973354372118935514408736603510938480714733471757432690390455011842047639582108462494234809554601885288216899832838188623117445421263910843938083075084809078827401400040300029287764354700643629200357703477516850817602831487042460289793660113094640870680772097704559337344540888122272492860946800585523499144541713458490232957037295616462342679569256212854677393557857736016190699435820096104381699895053792482558300590804145969411241466238236446035044287596308729268040001061745810730760102445477360873017300727005229510969694541806369904684530528727986136253576752683196580139828189550628057146225746795711823088612069142090831101914257198293890280722639770348226196595429369494037156427675626075185393735734967217735216242002038843994562186620898118836387016288523972516238132384227425674538295352302686465646891209307174359751097305420116510071353085733320236467616988670013972278046359061928257824174452366961139225018016897407547872626201488750323219206900594880631018377158817600639964366421822509370884116142017895175491042078931818623242734243841132447188145981334923389397775499167379348196882058275595794077986737872668382229912845683226969314837448128888898760044033943856945260529612435652886833233229243352383288659346325328119823421779987021363283427849128474573483310709528563787940118808451505333079820834966633226661044159942827133193419138367668141750261609837871842656887173920824700404934546609610349055296097405975947378691)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece395_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece395_q852_oai
