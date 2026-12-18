-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece163_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:00.500139+00:00
-- url     : https://prove2.me/submissions/38365a74-b571-4ae6-9f34-89293e9670f4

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
private theorem piece163_q852_oai : Chunk 3816148648 3816160744 :=
  certify 0x6ed23652db95ba5d9e1817e3f20eaf575279770c0658c46fc0f6c3717ec7dbfac80fa2590a466d168eebe9e013c99377f84e11860291580feeb879c89618eafd6405a89875ddb3510dc7a1b7c69c9fa36a6bf0312c06f97f0dd65bf5721e081663389b769e3001c97c9017823de92bb70da446180b8ed50bb0b3d788680a7e6d6c03ef5e46674a71da7cb8ed45d8cf3bf35ed672c058ecdbc751a882ad60801479a3f251a0d73b5dc90046a25dcbef34473df80b4933678b7b524e1377b5102811e24aa59d335b7670749f75f14a86eeedc90374379d9359c8e945f80c9910978c880fb7558ccd101c7b6dccbcedd569d9e9d59be51531deef0408d198220cdbe0ad76080f3f168543841e3094f49008ac66568542785d7a06d413604a4187f7f043022759ffee41f70e15f8091d2e7bb4fe711a01edcd01bb80cf9de49d59711e7d2aab74d3fdf8711c08a6c31abd3702997602ad5f4571c1bcd1bd3b9995404bba438fd8345dceb849ea82cf3215f1c30214924bd8a16ea17203e7c18facdebbcc6fc6d3403d11c2f05a1703f9c86023d75a44fe5793fd030127d700f4d60a476cda5b71ea990583f5a609baf0905cf023f3b9f2241d361a3f13e739ab202479f0405c174d02ae397a9d4ba98aae068dbae5846803936f1db22d3a97830c304b238085e76cf9d33236d2fc04d0db39cf874b24e43706a604cbcab6ed8d739b6e961ea6516947077fd01920149491565f4cb310c6bda393ecad1c0593960269a592ade2e80d63714089669ed39f02c2d9e80a8c6757d8cd83fd580d734c008e98dbc29b8565c29c01e63a7682c9a6b14b03e8a078c022555f346797cbc269c17e980cd0319d82969dd520633b052d3baa40a8742900ee42b853f909602e6ef20dcd8c3a58f76f565700d47d80b197129f71e2b5b64112de7bf2a1919b440903949e539db265a3181ad9d73eebecb19d13407f0a59153879adf0628e0273cad37ac845e96f404c09848906bc285fa805d8ae04f4cf04cd78aaed3c4fda9b46c7b43c3c8a059e02d76e84a273eaecd1a098de4f5cde1dab23813701c55288aa8e1b18ede20b06baa1d9605daef944df6b504af404b7a30b1805be935e383ecae00909ca0c4a4d778e3f51e746b01e69d09103f23a602600cf927f967b2dd375daf26ad7fd496ae3812320077becf2cb96d8630384dead55d81b4c7a280ca4a0011b8b523de48c90e180fce61c6f25f62d1efc0385a890877fb0d9501109e07b752295a797aecd22d3e957e0e004ef48a01f06b8225eea2cadb22dad6a52d7dcbd99607a6fcb8c0e04abb703d37e5c6070255db80a92b54146dd2474d21ae3f5c0f4df97181c09576dda8a2ed09a289d61f193a5b540dc987a0263055db258d1332dac8aa45d372403f07fdb5c225579b08b7febf205d8a4c300ebb91776b4941b54551efb82c90ebf0185621d4cf46d03d5e52851090f9cacb3c0ec7b8a106f03c56c9a28001a703f0afae261bd0121855a77a26cbcb8432c5eb81c08ea161af3cd34e554e35851db1343a3ba52a2072cf7ef896cfaed15cedbd9cc19515d4e8a03532bf8954928376d2eefe97eb6b77e06193d082c823c0ff25d9c8bca8b130248181fe4bb3917951626049020577e05c588fefe998a0220e810de420a7ec9040422d50ba511ef16b6524b03b600e09c939474fbbe6f3f3afda507757a47f797503aa81f4c5cf4d0748aadbd3640fa2f541c15cb1aeb36a806e3108f42a3aecb843822d0ead7098b5dd7e6811d6adfb9b68430ccb877a30f0f978ca1e165806200d55e49b2cb8d999ec0f80f05875f818ff560f46ba8acbebeeb69f4b092072181b0cfeb94e8a83014d537f37c8abd7e076ac9ce86822550025f887b0602cf6b176a80abdc935802bdeeb8dfdb2db7038f27389fe6e25bf1e550324043ffddb66b145d0f3d2218654ce7107e38869c3318a580a623788e3ca8b1b4318b7f2e9a899589ca42cd094f01affea0571de6cdd598258040d42dba611e18c674501db2f859ceb46a5abe18173d550f6e5e0bfbdfddee55cbf72a48672c8aa574a031f5c843bf16548e83ff7ffd365500129fe44434e13d979fdcf5543db9782fef7f77b9576221f1fbe349330711243b6210efc59523a0ffdfff4d9540cd9598dab2f283f75e6449b93de2cd2138487bb357e66bc1394564e50930e9cf5a09fd8ed721a3422af22cf540dc149560925961a71c7651c895f85fbe5469cdbd9159c6a220370096fbd0718f9e589cb94a4f656ad10048dc57f7c96b61a61df19c6ef9938a149c9379d487d40d13a7b7bf3ece8b27ff67da5ffadd4eecd01d1c07a77d115619213e7d6294cc496cc5994cb95b206834bfce8cc8fe6ef26647491d54c503cc4f28961495f451b7a3becabe1421163f269bb461bd7ff9023f9bbc9991d247553140f313ca258524da93a26cf6fd84478ec58fc9a6ed186f5ffe4042b1a1bec83888dc025bfa5c03d2f44863a5efbd9035ddbca53998ca8eb930d0c06b718b49fba73dc6f3a7ebca80c47540d28bb53bab3be76fecb27694ee9a8688563437d907111b6e66c3f259ed9388ef12cbc9ccd381c1aafa83885d11dc4817675dbf5b07bdc96341dfe39f7002a5aa061bc51ccc4da5937a8ba56b1cac60f3842b1a1bec83888db83361f92cf6931dec55ee9656216726c08005e303bdc5efb0ca7af5871f2b4426ec4c5032bd0d4c3e4b11fd05d1f533c2b6c1e6454d672b125bc3d08dbdceff7a963899e9eebf920e9592d2059234a84b286e1c2cb12f4cae3b92a81da9814fb9aa8acf7e3b94097f6eaae1e53c786bcd862ae37e75f4e0cc54d178f3d01f694ecf3c09e63928006e800017ffff7fffd800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3816148648) (instOfNatNat (nat_lit 3816148648))) (@OfNat.ofNat Nat (nat_lit 3816160744) (instOfNatNat (nat_lit 3816160744))) (@OfNat.ofNat Nat (nat_lit 125739481249675834024490056902538153871855633756635350983536223787240376032514638139724438148790428106836580237580452141669625968101608336254700196202290061917564893876584384389722639553052550662528459445470527824779638624888213624350771906104214030901976125327983527800604681786816326985102584036133165763010668242525510605139859037636725278084447391217449383751469126351388987095798810232555464172938178614593776619885353416770146574738028497443957312375328251955493217298886917777693378187976122153271834687839411957522279810372539642051540491017542409074885014550715655569068342631510004597970464087701742427024086673191040658386512362703445548267403199191680837358372683745343629027133514595576580474179514394533557764227230411265708014106582885833044667066018476713953861829205164331695758031647295483005351080750410525118662788570625196567274860770922274532475508585904289697892096458721464382851655835784506393892777131692726305902515941934509949242432039603974709723983691822325173421007498155149905862967589086692577500601982554004243332889223637916514680787355133413222317240636865011815918004394250667725628339203364541348764527009999067191690370581457736191020019395952001441277724458573515509747518649795091642690467546252376004875347707701653643688990882525026936882653246501538118649005941121249543610914331014138744635131156815438469158205872369022635821003740900103691160802828260199493062871426602661754654101739724423353728564169761995733282596889809098102916590179625808916560830191233831133795941635643486547149810313473026189047960090794387404625816231897169200686313620035124414618564713351923160512957195539826136969173741688454005543975718296476480917086389911017930850763246050197482952864522529046157623021452601249317698954844212916597423608440313947856433483553711294557131937212572850474716296060594321363594118261128857990329194603289607192189293824817348072642411438738707355932475412314716191342488277124480964836998727396836486985915554736738274271342558513314801879514765879343111694272411224495553115477261362603673656418818838613697204970492257301845203688536214997850324415320617859778401674804305406987289308427272647161554276403457201259284802179256933615628354578115782161102361799117410211840382556650161815108321082599061655769976491657198599818564276550784328420380235677971845098657803779986777086338857157548548732473772725267654657425189667815808957145395254215326911089817985291260291187559428882572106680662092217529518638886836306630127236996346904676949328875870563894253073096777641816992840978473645690224206527363398435761799854434782610615429049137406830003239729781373772734152496002365924207322779584509532332657131930992532637784881669765038415276370613800037124595199652489013615208940133443451305644902384458258923835060590813340789394957831800075772794552678287088087241588752388921594344540135756481906170179811170226505985945333796502002099089425761391965056408613480082952819228993308972146213190620855625573214815812676903884040604007434910655851386188722234177892678939202827337065899870114285458654575956058839098282521688186752424345278899307520588179272626962626128516270090314624539999510271442411042796930383168646918078152302599217690288608312589110637038509810951483861492094204967449729724828578708404561016078825214556911062840291417057747415345914942077254134335362125966364233859092494945659355123112824663376876315520972511444455275352982796007643245601605837475353682019124206937730700016710205215545881527664883329866271021583192640206431563032666805852417298548270222021611992169521112553601750718130758144604221560607485461680127890457862870650137939417859555851354409587989313295626942375971129376644385010986360205134732236311275302189682019975564526352556329694226930499633622441470730573914276453289248134053892990254888119834647785601705955082124171628782657242403968483234083272416012750716240143472901211404584357655219366828132289727111664444799819209767473996494770301352538003196128864074995823014730481578509845188824683958865795230233567911295149548506939942384389208039412053691854115438889045830121202000829360239542590389056022166647607916744573782602154373498221636209530411613367912407452815592050617317734703524086563420790675899311037213850908230998887948472545383020518878597291914020123004649927384069725201953402999525070128464002398660715171013906156624888538719098555659163031233033911658873541895336511353026006516852457385217899911698461760636478180798425987253382034750477072018437172879342182576640081293602255135247667693746331080666892803542838067428058504830241271403818243847419117944137408889898895060186642055098709792990756185101365787146307694624230753792883592171374865830820657296919791442249190533225184047498460954908338647775004706789303659294974786695751983854049377508641842332748560264675296851289004393898361228735092638216160003321025014612407162521065830297797255604544905820593437291458760089796608) (instOfNatNat (nat_lit 125739481249675834024490056902538153871855633756635350983536223787240376032514638139724438148790428106836580237580452141669625968101608336254700196202290061917564893876584384389722639553052550662528459445470527824779638624888213624350771906104214030901976125327983527800604681786816326985102584036133165763010668242525510605139859037636725278084447391217449383751469126351388987095798810232555464172938178614593776619885353416770146574738028497443957312375328251955493217298886917777693378187976122153271834687839411957522279810372539642051540491017542409074885014550715655569068342631510004597970464087701742427024086673191040658386512362703445548267403199191680837358372683745343629027133514595576580474179514394533557764227230411265708014106582885833044667066018476713953861829205164331695758031647295483005351080750410525118662788570625196567274860770922274532475508585904289697892096458721464382851655835784506393892777131692726305902515941934509949242432039603974709723983691822325173421007498155149905862967589086692577500601982554004243332889223637916514680787355133413222317240636865011815918004394250667725628339203364541348764527009999067191690370581457736191020019395952001441277724458573515509747518649795091642690467546252376004875347707701653643688990882525026936882653246501538118649005941121249543610914331014138744635131156815438469158205872369022635821003740900103691160802828260199493062871426602661754654101739724423353728564169761995733282596889809098102916590179625808916560830191233831133795941635643486547149810313473026189047960090794387404625816231897169200686313620035124414618564713351923160512957195539826136969173741688454005543975718296476480917086389911017930850763246050197482952864522529046157623021452601249317698954844212916597423608440313947856433483553711294557131937212572850474716296060594321363594118261128857990329194603289607192189293824817348072642411438738707355932475412314716191342488277124480964836998727396836486985915554736738274271342558513314801879514765879343111694272411224495553115477261362603673656418818838613697204970492257301845203688536214997850324415320617859778401674804305406987289308427272647161554276403457201259284802179256933615628354578115782161102361799117410211840382556650161815108321082599061655769976491657198599818564276550784328420380235677971845098657803779986777086338857157548548732473772725267654657425189667815808957145395254215326911089817985291260291187559428882572106680662092217529518638886836306630127236996346904676949328875870563894253073096777641816992840978473645690224206527363398435761799854434782610615429049137406830003239729781373772734152496002365924207322779584509532332657131930992532637784881669765038415276370613800037124595199652489013615208940133443451305644902384458258923835060590813340789394957831800075772794552678287088087241588752388921594344540135756481906170179811170226505985945333796502002099089425761391965056408613480082952819228993308972146213190620855625573214815812676903884040604007434910655851386188722234177892678939202827337065899870114285458654575956058839098282521688186752424345278899307520588179272626962626128516270090314624539999510271442411042796930383168646918078152302599217690288608312589110637038509810951483861492094204967449729724828578708404561016078825214556911062840291417057747415345914942077254134335362125966364233859092494945659355123112824663376876315520972511444455275352982796007643245601605837475353682019124206937730700016710205215545881527664883329866271021583192640206431563032666805852417298548270222021611992169521112553601750718130758144604221560607485461680127890457862870650137939417859555851354409587989313295626942375971129376644385010986360205134732236311275302189682019975564526352556329694226930499633622441470730573914276453289248134053892990254888119834647785601705955082124171628782657242403968483234083272416012750716240143472901211404584357655219366828132289727111664444799819209767473996494770301352538003196128864074995823014730481578509845188824683958865795230233567911295149548506939942384389208039412053691854115438889045830121202000829360239542590389056022166647607916744573782602154373498221636209530411613367912407452815592050617317734703524086563420790675899311037213850908230998887948472545383020518878597291914020123004649927384069725201953402999525070128464002398660715171013906156624888538719098555659163031233033911658873541895336511353026006516852457385217899911698461760636478180798425987253382034750477072018437172879342182576640081293602255135247667693746331080666892803542838067428058504830241271403818243847419117944137408889898895060186642055098709792990756185101365787146307694624230753792883592171374865830820657296919791442249190533225184047498460954908338647775004706789303659294974786695751983854049377508641842332748560264675296851289004393898361228735092638216160003321025014612407162521065830297797255604544905820593437291458760089796608)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece163_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece163_q852_oai
