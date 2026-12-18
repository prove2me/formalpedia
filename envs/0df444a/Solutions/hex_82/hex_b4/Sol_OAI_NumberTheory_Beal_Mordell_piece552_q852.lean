-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece552_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:42.315333+00:00
-- url     : https://prove2.me/submissions/c2b174d5-979b-410e-af27-3d93ebef89da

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
private theorem piece552_q852_oai : Chunk 26466519584 26479096856 :=
  certify 0x866dd46bcc328ab4bf03d8d76ad40e25fb6706380607d25a2e277280770c020bc7c690ec9d2237e02363b67326747da89fb240321f31e18a888cf595fe272c818078e580a4b80b4ee00082000082517bf0df04b1e6499920499a44adca921b1ad8b2404a2cbc10fcad6c7b8c8e035a0c3817915d6c7bc3008ac54b104d8ea11fe1809702017adfb8da3bd022d5b1a7fb9c250ddf818df47b6da7783100a5fcedf66f6a40be4238040cf774aed1e170ec02917068b1ecc8923f29a6a604442e06e6616cc3c35aae5f135b3c61eb1d9602d402635be13ba6e1c300ba2b86b3138dc5d363d8daa01e399d56c715ac3780039800020ccb9a8dbf64da68f89960623c4b216706cac1f6bb3402d29714a9cad09387e49600e9e89f60d85f2ccebb240d2e03be2aa258fd389e480e9a9eb16a872d3d652c900e2c16000a741db6118a05b57445a1936f99707140622b56c9e35e1df76081c64f744d3efcd831410364e288ae7d8572e48200c2e21b9be86b438b9ccb017594de9e5e9db657a015ecacdfb01c2d9af40a63f850669fc03776004b3d7fdd5bdb55fe21f4bb640906bab16b1e567d80c20b2edcace488c7c90003f02f48ed412cdb2d9206bfb5fa7f761fb2f9958f4b30daf926c28ae5807d3d796dd3f837fb8c50099640147ba9bea44c3583aa0663d870c5b8f10ae3e1ae5e2ca27debba71e2804ef9d3802f802cb5c6ca7ad3cc0cea346e266806cf5ba708e3713db90c0245388a89e14b41dac08f20b6018f7dac82f8b456e3d1bd060e7ae626b9576be6807137b4aaeb56bb380039800018f4b594bb66f7cdab8601d5ab5e1a3334ec93c30003996ecb2d57004251d5298190ab8fdf9936b34f6000e60000667c513be3a2701e7039202c8272cb03556695bd34b02c0af5d283af2671457920152d3fa7effe4f4721c700fa9aef603d9803d5f80b36159a6fc2e46abd016d64626dd1b9bed278a0657710e5f66c75fbf3140c5f8e57e5a5d7b57f8601c7d0a2113e67308bf03a07a03fde693b75d80a2a0b6bdf26b6180c1008b4d065ba097799d804b76638ba354d2d2b71c0cd495b660cae72d5e805cf815e1125927972575a55016a5e3ebc66243e71f6bb741ace6c6725c8e8cb00bc6ecba476d791d5453026b8043d4767b2acc62dbc5774dbffbe3df8b372b96067d7e68b80918b5c3040ee0761995e6654777e005d120359b66ac6e40015d266acd501a9ea0800bcbbd86ad36d6240a558e59009a7599d1b1bc0d71e1346d6f465c93dc2cc30324c6625816345d17a007a823b2acee9edbb032034310eaa555d00071000004947b2519e761867de32c0af794a0a31eb038c8e281a2b5775fa49cec84fc503953658d098d53ec2e8a00e7a292fca15b26bac302a708eb9c104ccbf7a02bb627918c659f0587470133cd8e18a1ad949d81359cf7da71ef8c02f0c00bcc2d1a3a5ff914fbb4fa601e6038260fe00b2d88bf90a501eb9e54df800daecb9c95ad3b81629af35c01debd959212a019c7a4a013b826a7c0e72d772c02c85286769d45b0007100001c058d98ab65447c7f0c08003880025800077ffff80002800008000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26466519584) (instOfNatNat (nat_lit 26466519584))) (@OfNat.ofNat Nat (nat_lit 26479096856) (instOfNatNat (nat_lit 26479096856))) (@OfNat.ofNat Nat (nat_lit 302589371817425172694363285547156731293912039932936904611119053954197064993886807673335167916141147763335596582591754509344746745291614734488625465001706034180341765042991942862717754351347683320311109171804385318506237351541188386364501028014628269136446990616537715108696752169336709963079564042947148464846960207424087725963829724836644361391097018116932395329949009396895141451247467685074705742928108657780459118831562038384156568883688151234124807818043809623984145712254145001435902019593765162979712948952812478767535715540197317685094235569817679115706099783699136754847483219100674150803112931046798677101509942634659143781386676902335183984105535624496395495605308632190966231979265340841587729849109886369583034730432905301748787340106525019276321201308461481217335272436365148411871291627921621371310919224850688578385155608213000656124302237240671132968862643655262258722298318553071547287874666647418046664500308028327089658425878175613639932245133629648095931297792866999439682364703423806961569353731298883274865185841469795456040364991770532903556426832247396428397879180053056530226545715298783726552115499822173184404523738290195227635931694586642383803682410164165991543100435241326880425805362970419021254108197281415565595095737463636124663384871670480017615897312775311684137878816054642082319203317314259134735507880446479540354735111353009226419873643939199106956170901298599056764759446001996885210504362857597012425879627738334523918240103074080209058941195752657146938997177701292043855598439669018486603774818542627954489032959433761335366767626865762173619669620151934295138804657198686993898054958405878594612475442382431696120518581326037948064751764485480768291300073464246937244409859399087848893682040060754616047734767786134173073513173650321513272239504598224760265750683134436523443154560264635053673241261572339950889926643496310370730762419878591409740619781092224508255020599870858458041753542295811336584330729831677436521019823215435092776702476057183332689242280703680832975238386588271674414549470019854173965879163690979303234288343267293833079320983433822112052490695018713634438499655284417266044437540735063275989929287822996295933095409462999449213321303206519052879408396814547767284509353065082572182512046492009584715497419388540888462745924289682773856359764593776305418019093529600846139982473583281755923826805676569845095762065987632902280061545768113410566250019852367093855435501528964381666904212783048413247317680329868053641467806768340148691535312387291236473001257868729450833786922639099482254678262813947120722152123745975492202159372976490664662590891959098952933336535225696939030822368204678421699773314631815059783983557359533534316115043336193877499220394122936326) (instOfNatNat (nat_lit 302589371817425172694363285547156731293912039932936904611119053954197064993886807673335167916141147763335596582591754509344746745291614734488625465001706034180341765042991942862717754351347683320311109171804385318506237351541188386364501028014628269136446990616537715108696752169336709963079564042947148464846960207424087725963829724836644361391097018116932395329949009396895141451247467685074705742928108657780459118831562038384156568883688151234124807818043809623984145712254145001435902019593765162979712948952812478767535715540197317685094235569817679115706099783699136754847483219100674150803112931046798677101509942634659143781386676902335183984105535624496395495605308632190966231979265340841587729849109886369583034730432905301748787340106525019276321201308461481217335272436365148411871291627921621371310919224850688578385155608213000656124302237240671132968862643655262258722298318553071547287874666647418046664500308028327089658425878175613639932245133629648095931297792866999439682364703423806961569353731298883274865185841469795456040364991770532903556426832247396428397879180053056530226545715298783726552115499822173184404523738290195227635931694586642383803682410164165991543100435241326880425805362970419021254108197281415565595095737463636124663384871670480017615897312775311684137878816054642082319203317314259134735507880446479540354735111353009226419873643939199106956170901298599056764759446001996885210504362857597012425879627738334523918240103074080209058941195752657146938997177701292043855598439669018486603774818542627954489032959433761335366767626865762173619669620151934295138804657198686993898054958405878594612475442382431696120518581326037948064751764485480768291300073464246937244409859399087848893682040060754616047734767786134173073513173650321513272239504598224760265750683134436523443154560264635053673241261572339950889926643496310370730762419878591409740619781092224508255020599870858458041753542295811336584330729831677436521019823215435092776702476057183332689242280703680832975238386588271674414549470019854173965879163690979303234288343267293833079320983433822112052490695018713634438499655284417266044437540735063275989929287822996295933095409462999449213321303206519052879408396814547767284509353065082572182512046492009584715497419388540888462745924289682773856359764593776305418019093529600846139982473583281755923826805676569845095762065987632902280061545768113410566250019852367093855435501528964381666904212783048413247317680329868053641467806768340148691535312387291236473001257868729450833786922639099482254678262813947120722152123745975492202159372976490664662590891959098952933336535225696939030822368204678421699773314631815059783983557359533534316115043336193877499220394122936326)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece552_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece552_q852_oai
