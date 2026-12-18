-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece352_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:41.973542+00:00
-- url     : https://prove2.me/submissions/2abe1e93-fa45-46aa-9741-65b1532d30d1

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
private theorem piece352_q852_oai : Chunk 11592116452 11594966660 :=
  certify 0x32caaf21b9df67dd5ccb2c0b45a5bb6cc55e540a0248189654260dceedc3b0b49006a0fe7f2b4116bdd81b28b1b99f8923b29791c0cc7145b42b17af55d2281a9a862f8e6aae61610c0965bf706f78c3cf27e281cb7a43a18059240e4102980cb505d89c18621925805ae68d3596814923d030fb56b3be687895fba9206dc3fa53b10f3704f409af318000306b62c28426802f687cffcb45fe0ec0c0dcf88bc2cb11b9e81039171e3d8832fba41037e007647594494646181e0c09f06d3ef3828a595c08e0509a1d4c64adb0485fc7034181eaf7cf6a9f61232f0b1c0cba47fb8ffb944e088606002104a49415d9da8c701637c023fc2dff211f806a0018b36d552965645036b858c1f7a8e06928a381b977d7cb976a6aa0a44903064260c3d7d21ea81e65815e42432a9c7e00224a490356c61d339b1805ac82036d50690af3737b4d3ecb0248e7bbd0ccafde5b88a058741f9353e3cf76ce4cb01aef9500773f75630cc9203f88f1407283e3675c302bf038f0aad385099de381c3f39ad0b911b31a7c490386cd9467a6dd995cd6381001090000909b2017c554f875c30f2c05cc34bc95c7b022b60e4819ec42c05661629fc545032edf61fc6edbbe5ede38160f5c6fac4a08e20b0c0cc109b6f62620ee0a8600c61ec50d8c3778c17b240e39ea4a6f8e7c3b1e818ccdb1cb4c10e67bd02c40773e94fa5ab6d08c9a0601d2e317c727d9e4c3022a5f03c9ba0032dba1818a66e4c02e81bcc5a31c0c02a5fa0f47c1133b28e0637137e81ee981d010b240e84f1ae5ecc222a6918e04f4baee91482da127c3008a440ce1a02b92d22e9206172dd466d9ad55e8d2cb021233b25e48cc6109f81001250002cea083c13f39aa620791c07675c09b1fd2d06c56696054dd09dad71fa5070a1240aa94d94ecd03cbf6e98e07678243d1bfa1176891409f5734c9909faa75062806d01fa7961cc44a6eb1c0c2132db7fcaeb16ca08e06bc4115b94a5dc013040ab6f0176f3760677f22814b4185e85076f11e931c0ea7865b5750a0ecc88606d66b1b2374fe8252a1240e63605cf20f97c1c804ff14810c9b6f5b3e732c0c9a6546eb4176f8aa08166342ebd7b89478ec0f06077d03d4370b3b457c43027962dedbae202948e18191d66a57ae49c0fc90c0ae0f2f7b9ac5036ee48e055ec6250965c25e3345240d06b58ec7e40f4e4a22819b67fc5897e155e8a1c900e3e1d86d1a2be40021819a79dff41da612220b1c06a030f066fc853f7a76480e5a48b02dc511f7b044903ebc00a65ecd79f30b238199cc9e873a849cff9492c07fe9d9bfeae171e809d9601441d7cd1c205097e6124071bee939bc730e2664248087576177858aac5df872c0800978002478829cad8f8d24ca09e481d2d760de5b8f26e9eec903cb7290d1efd78d7b9a9205deca306162da6ea5db2403366438c29019e8b608061e214220bc8eb62c10398a7767b0b3aa8ae9ee581351156151e30286efc08009c800637ffea7ffe580003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11592116452) (instOfNatNat (nat_lit 11592116452))) (@OfNat.ofNat Nat (nat_lit 11594966660) (instOfNatNat (nat_lit 11594966660))) (@OfNat.ofNat Nat (nat_lit 2901585287239125624796429907376307643013591376368160081317612934949499986985815583107898195384060809997982536788591657541696593175957290055476406872924027064698918031541939122479266744935649419178852453259455524376546714152390530605611817733306325073394432401436872472698580361567761640333153276386740123611420225397883470734222015102891309976798600704018695403986120887482807768990061473045691129978507928146208918229645637801503586126134660996388539517261014861796436052819048589042952777336594720302672943628309244895379073102680644716769930335432548843018794008503022946301336053623361806545811015310627257498002440499432220650969973435788490965113656650027035391532134283540719266799093993431561961098703542091537047356028106019464515244224530864129242083188809370252149797512449095565968465124647570539499975228455296981499973104673367694147411043205574961414261166270113646719685647574036809794046649943380635210213635889434504075004871720259864847774390346269574609290578150678433922515348520750232595908089395255207451639452753649644733738702553663656040020449888473634115925169557980275275744969415418902646033365262784993813781882888841641605948673156956114835518719190463726383785564921033333890135512936613142166554250733340531164171541768716167800490053792166005984697608218784885614857837768861713813736034028384708628466629880331994255643566198076620706568442330670281888160676831419687942749451315404643521883290177752594089398184672750080406193989823075255669761722632597565883819571198317310265719992769234998099620087807967852901315770913047246235403124796646351279683921604091506528653439707830961376223216059644985297988543568626943645231335229827636869324339698030852551001955314386578164740623148959715898785451195054029384185555319371998295152708719355621256543682543523472281151940860232547879998661914157305540118542085343278366147066985149828350476284094859367600677703114047808659660034881220352714647387226472640752001524287840642431864277466245452602635572704579546546879345935337927689824040462768949186717483651219075269467697147408759458267743096734615097630756226979743108164124339382461309280258715177306104050501091332334716635249134546807771335160151656349597995630150823804602150833947942430930991440288662539821791207127777543312831723068909773220027736858266169631747268967633313119254275074059817114480820928608045468303404971477329620705939521672871939939264746934379456379755974588966636493025653794257381853490825271459086864139070074046947427539015438820513776580262634893571941332745514792782847964738540597060284260061406515365096276588525300271476913646786355746837102594) (instOfNatNat (nat_lit 2901585287239125624796429907376307643013591376368160081317612934949499986985815583107898195384060809997982536788591657541696593175957290055476406872924027064698918031541939122479266744935649419178852453259455524376546714152390530605611817733306325073394432401436872472698580361567761640333153276386740123611420225397883470734222015102891309976798600704018695403986120887482807768990061473045691129978507928146208918229645637801503586126134660996388539517261014861796436052819048589042952777336594720302672943628309244895379073102680644716769930335432548843018794008503022946301336053623361806545811015310627257498002440499432220650969973435788490965113656650027035391532134283540719266799093993431561961098703542091537047356028106019464515244224530864129242083188809370252149797512449095565968465124647570539499975228455296981499973104673367694147411043205574961414261166270113646719685647574036809794046649943380635210213635889434504075004871720259864847774390346269574609290578150678433922515348520750232595908089395255207451639452753649644733738702553663656040020449888473634115925169557980275275744969415418902646033365262784993813781882888841641605948673156956114835518719190463726383785564921033333890135512936613142166554250733340531164171541768716167800490053792166005984697608218784885614857837768861713813736034028384708628466629880331994255643566198076620706568442330670281888160676831419687942749451315404643521883290177752594089398184672750080406193989823075255669761722632597565883819571198317310265719992769234998099620087807967852901315770913047246235403124796646351279683921604091506528653439707830961376223216059644985297988543568626943645231335229827636869324339698030852551001955314386578164740623148959715898785451195054029384185555319371998295152708719355621256543682543523472281151940860232547879998661914157305540118542085343278366147066985149828350476284094859367600677703114047808659660034881220352714647387226472640752001524287840642431864277466245452602635572704579546546879345935337927689824040462768949186717483651219075269467697147408759458267743096734615097630756226979743108164124339382461309280258715177306104050501091332334716635249134546807771335160151656349597995630150823804602150833947942430930991440288662539821791207127777543312831723068909773220027736858266169631747268967633313119254275074059817114480820928608045468303404971477329620705939521672871939939264746934379456379755974588966636493025653794257381853490825271459086864139070074046947427539015438820513776580262634893571941332745514792782847964738540597060284260061406515365096276588525300271476913646786355746837102594)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece352_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece352_q852_oai
