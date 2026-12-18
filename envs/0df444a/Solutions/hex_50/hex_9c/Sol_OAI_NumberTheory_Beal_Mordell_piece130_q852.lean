-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece130_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:18.733651+00:00
-- url     : https://prove2.me/submissions/81f5f69a-36fb-4e68-8e2e-169a2f6ff278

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
private theorem piece130_q852_oai : Chunk 3808573788 3808783388 :=
  certify 0xb31bd82b759fbdc936c702c5359e0cf84932a0029204a65d039bb9d4a48a23d34058b125db5f29857fe0a48193acac2187fabd509c50281ea10b76b39fc9bf63814af4cd191cca6eab43490272b16c2e36784c6992920497756ebfe0ca32e5fd2408b3845bc9ded9bab3a8e04bed3d2cccbdd61f71470223e1a4baf5c7e45b68a042d561c861e51bda5040b2ba2deec451e5c360814575ac9177ce401071173c0aa3159e78dcf373e89a481292b523dbb73549b41026e1876683cba357a0669a0390de8fdedfa3da4f409b28092f0198f24d2dbc9e0497f8bf746e996d0061240a276258edf7000dd45a4816c1bed9d7e7c2fe2014902ee15bc43bd1a53f57b920140fb4e059c4c16e40a8849644876f094c55e4811776ab668f8a2b03d02806354ae66d6ed1cda38138271d97f2bc55c65d1c0934b08c2dcd468391929688180a5fbf47ced63fd70c0b69d97e693c683e22d19604bd30a6433b42ee6bc3031e043f3f632d20d9f812d01b6c319926134fc06db32cf19efb8a6b4a696050b30c7d53be1b36eb1f1f4b43e7b8eee16a92011d12d9bcfeb43fd3f01cde81d0b13704d9280cc52b204c9959cec38d7a7f3ef9b1e441fed396bac969c6a2048aa9d91498cb3692aff0a8b88707621e8e07a42d774ae12ecd4097ed5cc4ee0f3c04990960519f7513ca5e1559bf028b2461e52d66ff6ded42daa7f4a5c450cf1a42c83b413b1c283b08b667ccaff4c6e78153965f6fe4615b4e454ebacd157eb37c6723815c3261156097f81b70c0a99f03858bfcababc48b9ee97f5e4807fe4e5912577eb6f1e7484b15d1aba8086680396fa7e4019730f02ee76b836164fae72a381ccc720d5e9c6a2d3d02a05e586def5cd970a8a068b7cee5af5aec6e40bc9660dbbaa597f46f8e050b8f4211adf5358ed140ceff5746a7dfdf67603685b6f91ca38f633347030feb2175d1cf79b812e058a963851402238c901147e60ac3434b678c6380d5f3a6cfb87c121f0f490269184bda4eaec6dde169a01e74b0417a4c34efeb7240aa329550e723f689a0812f4cb64f6bb78e71e1bcd022f3b07bd197e56fb82019e52dcf5689e2df2ad2409bc3437c41cd9afd72ea9e046f3773c8ad7f0e21dedcf02c5fa33ae33617359f81ea44f10f1bf34644fc0bcbdb04cf878e137286066d73dd47585840f54303bd82d9af0c2edde9f81eb7dbf42c62229b4fc0c2483e3b7ff345f3fa2804137a62797565b5190c0c0426fbaffc6d981da280b50279e2e4ba01d91450300c75bf4202ae77361814a81efc0553f9336171c0912acef965b4a95268602f66e18c9e28579e6b470143bfd12fea5e0bfc6a380ea35edad59025c404649012dc80e96c06930e7a8a05b3f294a7cd6e92f25140801ce8003d7ffe67ffe4800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3808573788) (instOfNatNat (nat_lit 3808573788))) (@OfNat.ofNat Nat (nat_lit 3808783388) (instOfNatNat (nat_lit 3808783388))) (@OfNat.ofNat Nat (nat_lit 146974450251084494393541942184525569246092508751850408172168961632071803463182840869390958411083811433465020491461025455299352883082161137922029587342430824540117586639533635062558349120546572150338092841126677344342610118615423423124231392557282768686132640128857319050506294756591510927434436743167324793211882741686163973066529842893318493558072344981653794309006558215936850748408829199293375973417468083844850904672457429790449168901482831468473496040175287352109197851997114972828093723729753512815588312016679260406861517388031644612095085330148320441754507938141855731015115566552492343392099150358680709199411452802576263357433306570880361401048867277458983130478195343595017340685456948572039570941077380853654473079054565298979567792800536268416601563925409094513602327788216843056701965927630939620423156046250565202176285759849355024283630000318548160619520493089880970321413002368149874026929183001725741540475168821945353131445845574363022006326419207171405925706120608462829795315612027979996102704075640709802599728872509376210211145399961241561696157815982973713308892089931739372412161938180571473156779238614620755461120857388405396014219785727760303538395827751795279232360365172799100771813984956604079288330110443344435783138515297958176264583705720203896964487893866593165752140013809118237148180217128325372071058948141832565411812018180992518180918843850961639086800155515871618372982148568964712921043667956328319342254056579339155280900440611650283795949664957432589693410675116978499428069291837686943983439825400291315053094284279232908224159508303526434665853847017103101204352070925561023637742391189214192433005720615066571537415309355921584590928855479672482195977207989165384266987365500356827794320517395396254211558807751528249468782208599591138388196373555522619347863137949182570510988844497416250737922371338245097743094612139994541889951598936824551665312056363166334841925108888283633424461184228944160297911995290704804836905744200815897069794604186989736053335390797073621999979028302269791634638307661079363770512732390083775944958254359916238885512975960109060494558672889676607279267818005956971696207384802327130126727885551145260707325249748361144158604025065031371670286097330366365804089325535465966568198462490800676405304011526721217990497544839659096464605236490133397774175893114487978017768023693268857801952937949612700052362702549350102835381445127853570295215305974476177408) (instOfNatNat (nat_lit 146974450251084494393541942184525569246092508751850408172168961632071803463182840869390958411083811433465020491461025455299352883082161137922029587342430824540117586639533635062558349120546572150338092841126677344342610118615423423124231392557282768686132640128857319050506294756591510927434436743167324793211882741686163973066529842893318493558072344981653794309006558215936850748408829199293375973417468083844850904672457429790449168901482831468473496040175287352109197851997114972828093723729753512815588312016679260406861517388031644612095085330148320441754507938141855731015115566552492343392099150358680709199411452802576263357433306570880361401048867277458983130478195343595017340685456948572039570941077380853654473079054565298979567792800536268416601563925409094513602327788216843056701965927630939620423156046250565202176285759849355024283630000318548160619520493089880970321413002368149874026929183001725741540475168821945353131445845574363022006326419207171405925706120608462829795315612027979996102704075640709802599728872509376210211145399961241561696157815982973713308892089931739372412161938180571473156779238614620755461120857388405396014219785727760303538395827751795279232360365172799100771813984956604079288330110443344435783138515297958176264583705720203896964487893866593165752140013809118237148180217128325372071058948141832565411812018180992518180918843850961639086800155515871618372982148568964712921043667956328319342254056579339155280900440611650283795949664957432589693410675116978499428069291837686943983439825400291315053094284279232908224159508303526434665853847017103101204352070925561023637742391189214192433005720615066571537415309355921584590928855479672482195977207989165384266987365500356827794320517395396254211558807751528249468782208599591138388196373555522619347863137949182570510988844497416250737922371338245097743094612139994541889951598936824551665312056363166334841925108888283633424461184228944160297911995290704804836905744200815897069794604186989736053335390797073621999979028302269791634638307661079363770512732390083775944958254359916238885512975960109060494558672889676607279267818005956971696207384802327130126727885551145260707325249748361144158604025065031371670286097330366365804089325535465966568198462490800676405304011526721217990497544839659096464605236490133397774175893114487978017768023693268857801952937949612700052362702549350102835381445127853570295215305974476177408)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece130_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece130_q852_oai
