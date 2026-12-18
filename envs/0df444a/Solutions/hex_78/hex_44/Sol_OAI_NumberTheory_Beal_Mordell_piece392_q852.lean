-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece392_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:51.739398+00:00
-- url     : https://prove2.me/submissions/3398e161-9fd9-49d5-988a-865db832897e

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
private theorem piece392_q852_oai : Chunk 15189973876 15194755328 :=
  certify 0x407c68e621bce6ebc1e3806ef7a5204a364b0722c900c5bccfa8842346fcdd920400013fff9400393fff8fdd64d8422786ad5b86cb03248901c824586352aad9a06c3706d3e4f6c2d9f2c70305313db3c8676fdb4ce580a959d8484bef225c46c90142555459f3297a3698a06a38e6c57f35d1c79d124036437788366c726dfc8e070ac70774b520eac4ec7039917b3f047eb6545f8191eff3fe3e7ed22a70c063b218b92e2a14945860547c98d59d9ecf75fc300f0c61a3623ae2cdd818c3736eabee20e8410c0d7a9f134929059699159607ecf61d79a7074ae40d4a6df16a1b0838a446481f9c2022e95c66ddd2b1c0926cd99eecb512676069eba974b556fd8fa4303ab4bae6da017f05d817830437276b72c08b0c0d5b866578902eb9b0e280faeff60523e75c8c4c503418175ca94c038e6c0dd851c0a85632963409f0f8f964804a163356678d5a3a091c03ef888964613e675658e06627d2d5e23d39d943c702fa8db3c72aeb3430ce3803f86186a4ee90a1230c06688d86f94600959eae4813a5d00bb1c2c60afe112c0779e1de2ce65116da96481b91732419a1d3777ec501882f36527161b4c6b8a045d9fab658bdb33fbf020b368d32710d8e6258a010e057d408766368bf028c36c500991dcf18186581fb9d922d72f438168249029c6e48fc6cf0aac95465817897d36a6cab5085de12c027a2993f318691985b79605ff0e6808d3cdab2f314090c60e47f34e4d06b8b9602030244995b514afa4fc5fa6580491ad33b29891ba22572c01bd873249aee2f19842481196cfd0d5a88ea938d4901b24dbc2aca7c6e51b9e58055de56a476d12ffac102001d9fffc2001ea000060a6bbfd25d5c390fd8a046bb2cbb7d4a9ddbaf0cb00f07cab2cc2b2fcf0a3e581370bc4ef77dba8ba9d1c0b2066443bae0e122078e04fe09be3b980f8109f1cb01f0a5470f36d0a2a98e3818a0e8208dd9c58bdcd12c0eb347f40c3cb805c9f8e0694407b270f0022ffbb240ded811716345e817ede4810a0737a8ca0460ea3fc903cf4b781515d57b470e38194ac0d7ca3eb0fecc10127a23e04a866e3cd6180c415cc2af42ca22484501cce7bd926a6c0715d8a04c90c2d3919566c96c302dba035d66180085ace381be5665292761d9ccec503c687fcd4ea79d9fe61818082e7e3d0866e8470c0880b88f4d83503297e05ee06f490bd3e7f84c89340276dbb1712ed823de8189a97af91f149dad0e5b3c0d2f57130b475b2697e07e2c5d393a446981b040c023ab2ce6d8451ae8605b9048be5a940cb09e7ec90aaf7777e07dddf57ffe7fc0618430360513b8f9c283266b8a017a025c47c9ba24af40fbaec6efc2dbad9a7e05d0425292e1d38c7b040c433433649ac55e98b8e04905c359a577696e6ec7030b672eb92cdab0bb16381e0c08007e8003e7ffef7ffe980002800008000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15189973876) (instOfNatNat (nat_lit 15189973876))) (@OfNat.ofNat Nat (nat_lit 15194755328) (instOfNatNat (nat_lit 15194755328))) (@OfNat.ofNat Nat (nat_lit 89163954288482325117485089513308894230339952042397539937473718102905786437306692335047029701874081333505101318708219165284750291206799492564951075670107519131253715925572455924356724747718740676648103378718561745161766686633057884623188972476812817908293858415331386205408807597325549846889688936917480617965172714719418125815164925722082226285018813652729875757200910460570158361466900427667569448010313630371200753953088805457694176931426506426080629412533569659955073087876133823791426977838087189699442629204903128845208619455163951419814269145812110876230426705027223902926282869365568131790342420618683840273330489171740427491686758492085491386557367483661297444808713971431520592141203268173554123148385822846134957304099992427411889908526046077907769048542320895908599394088677915410294335288892842508261789878003642568601753370392064230610708084891148143077497506344370996422762022820074451318859957050201521637621391324055279503750294503210927960485749477479070950758533971023503071120438303452430391428788539871100482368802966006447269614492602068477232897334936236345633961317033923753944884706057201838321289458472720201655284699763237903506491819637565180197285033863622263075636093877695759875359218121964670070181033681700559125609184755007639131243769262139140848312836571397783250815650371606929385389790784691092365511895865240100914604933332718772173816726192443581500766979128519291341770975475725639777258626359618686802157361993678506160743091751737181912534174808291645378791999981233708048818944270775872873765210244447645890201022131366266622529032642968623018904432573144878246281751735914502116536972994348249364212141423204583516942040381758978386661407423238427998755475685725474575139750238331766001884897544332229971355197445536841046501093757812753838439702729246147021618718841651541006954935550834911659948386460773408293463938516251629527126946986505352954158788316331157905446697447052873096937905521237013695993163318510191419912543269559245652638347267153451055570573733920734629102848462561349578850444028993565519772022426016570375366971029973923889512016386762491496532686522116942809463480635923377611273309879880449773411058450968844797297793062384429120929730337832064171055875900410734831538014284183082605253558157184801316515076729903901014452710860816926273704619208799920995195384236362478567595754247159276709422082089008654371362429656109211979004607030070594136611586408143339500466702653940321635587734410758860762457936422708192800114543689731) (instOfNatNat (nat_lit 89163954288482325117485089513308894230339952042397539937473718102905786437306692335047029701874081333505101318708219165284750291206799492564951075670107519131253715925572455924356724747718740676648103378718561745161766686633057884623188972476812817908293858415331386205408807597325549846889688936917480617965172714719418125815164925722082226285018813652729875757200910460570158361466900427667569448010313630371200753953088805457694176931426506426080629412533569659955073087876133823791426977838087189699442629204903128845208619455163951419814269145812110876230426705027223902926282869365568131790342420618683840273330489171740427491686758492085491386557367483661297444808713971431520592141203268173554123148385822846134957304099992427411889908526046077907769048542320895908599394088677915410294335288892842508261789878003642568601753370392064230610708084891148143077497506344370996422762022820074451318859957050201521637621391324055279503750294503210927960485749477479070950758533971023503071120438303452430391428788539871100482368802966006447269614492602068477232897334936236345633961317033923753944884706057201838321289458472720201655284699763237903506491819637565180197285033863622263075636093877695759875359218121964670070181033681700559125609184755007639131243769262139140848312836571397783250815650371606929385389790784691092365511895865240100914604933332718772173816726192443581500766979128519291341770975475725639777258626359618686802157361993678506160743091751737181912534174808291645378791999981233708048818944270775872873765210244447645890201022131366266622529032642968623018904432573144878246281751735914502116536972994348249364212141423204583516942040381758978386661407423238427998755475685725474575139750238331766001884897544332229971355197445536841046501093757812753838439702729246147021618718841651541006954935550834911659948386460773408293463938516251629527126946986505352954158788316331157905446697447052873096937905521237013695993163318510191419912543269559245652638347267153451055570573733920734629102848462561349578850444028993565519772022426016570375366971029973923889512016386762491496532686522116942809463480635923377611273309879880449773411058450968844797297793062384429120929730337832064171055875900410734831538014284183082605253558157184801316515076729903901014452710860816926273704619208799920995195384236362478567595754247159276709422082089008654371362429656109211979004607030070594136611586408143339500466702653940321635587734410758860762457936422708192800114543689731)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece392_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece392_q852_oai
