-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece169_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:07.150204+00:00
-- url     : https://prove2.me/submissions/bcdc88bc-27ab-4727-aeea-917d3d1c2dba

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
private theorem piece169_q852_oai : Chunk 3817051596 3817101580 :=
  certify 0x33e96ffc0d3bb863270c0f488bfce9dd82f6aa080e0e97c1e752cdda3d01a6791d79db344ba3a18184ee1573c369c959f0c0680ed29e30c9e4e760341fc865eab36ea6d04087e2f4703639909a7a280d97ffde062548c21dc501f8aba0dfc510e550a8a05f18005de334e81ed04058636a79dd4f904e7e04ce2e87b1347c058ec3034ce7e6b9ebcc4be7a05d9eb705f838653db040b733689ba196c919e80fbf1ba12db3f6759c101aea0be6e3ce2c9236369a065a88328d6e3cedd3f00c9a05248bc65409ea4e5812e4027496599a836fc0ca81c90bbdd5c9b9e80ecacfa9d6e80e9e8d6c4d01ad05d94bfcc9f81a6e9204107a0afcd0ad18cf4041909fd7ef49f21df989605a59c1028fe3bc57d314b03d11a186e81424278e79203ce23ac0e2b70ed630407d17f23e66c24f9e97a9602d875cc1c7cda5ff3f0258df82b3fd1fd1ce3392028267c34c76baf30bf0229060c214c1df981bb69a02935a1bde7d48ed13f016b7989466962b1aca6e580f63f30f39c323b5b39490382b8153f2e37b464bc92067747f83f29ab02946bf26d19eabdd187a580cfa0253fcde76b5a410195dca446fafb1849d1a580e8e8b55613315c93d024b6416452a0ae14353e5813d2d50fa8431142bd00a8989a756943d23cba380fe4848370b9cf3e4fc08ab6398f963e354871e9601b700ae9ec653b37020347cd7df07f28c6a1815380608548a06da105c903ec5c246a06e3fa7203fd43cb7e37c7104f4070d16c31d6358f854364809609a2f1ff7ac926ad1c06dd56f2934e2b03ec9e480e311e6d64abf4383d00bb5052faf75a68be8200e5936cf874e4b37026db29e9372477ab838a045a690f69613ffb2f401884222ca883dc272a2810791a6b201bdb101bf859127eaf28578ae380772c26f0f6479ca0d45026f82aa1a60a8f4c678a063ca999f1a0571b70142ffc26344374a3a82064a9a16399b50454bf036d3024bfb388d9eaa1809d25cc6030dc5d5588c9d100c4f7a27abf8599b7eedcab00e7ba608b8345017d87584b60520c0c7e4343b2011ca1d89b527acb6fa7e2a1ec6cfb82d14a8a02c84c8cfdc55985a1f90cf00c45c0c515c5249b7c06741833c467e42441015090921638efd025db961eb8051cd30e7dfe81edbd873a956d79bc394041de9e0373741fac0d837473f011d2cc4782f4a26d06599a00342fc275f4cdccad04081669104e7ad132d84269e03a6c2ea668d7107750404e28ba06d0fd43ec7509d6ae019cf2914aeae54d3e4c8f92e06f53f13b3db960427dd0863493a11ed430307489d0b3c266e8b5ca580eaac03bd898dec574100ed982a50ae32e63f9792025558b99e24ef2a4704054ad5fc30c7d9ecd1a64186c806957f859a35ba34f0cb9a471f539b1ba8ea3815b7d54b951d16f39017a2285615ec4d95ad897aaa03d0cf3bca07d4736ee301cccf13c4f56acf46581b31609fbbd7b1e5efc05f29116bfc30bc6911f8aaa8118555a554faabedba0f05bcf84ac3f18acba481bc2d8368c0331ccec054de1d2ef075c693f14a6aa819a41b1e28754934e4f440fd9634c626db3f92017bc123da006951b3f023a574b07bf3acaada180f867cadf2f0f524cfc0a134f911a6eda1c803e480e36892793e6867f2fc051eee828f9bb495d10dad1ae06744810eda3f2c3b4b0665241ac7669fb68e0403508eee2f5c98f3f0344da09241746342656381c5270a6d9f08c9b9027af56f5bd41ae9d9a180ec4856f90d014cc03df93367cff5067921fa680ec4856f90d014cb7131249002b2b9d2a7e28121326cd709a5feabd014b98bb0aaa924ce979e581a2dbc03d48b7ccbf5689e79b8f84ca280b307dac8c78e9bcf2a2d51021ba8f3ee7a39df679faaca2aa6fd9d318bf98d3406ecb92de52cd986ce65b6749a194b18e9120d100d874754799659f448203f5d2ede8a8dc0b70112b235168d91f48906658112dbce4946bcacb5533d4678d496b62aa080770a5b7820ffbb4f515e6ed6c0e6cfe97b115d066dfba7e17e2b1e6d1cfd4300f19003ba0afe20b29c34fab200f9e211325e5726e3e18d27f25d59d9f5fce8e0618ecd32ecd32ae45040558b6227d9655095f7e8ea605ea233b83a1e24d3e465bc7fe27954ba6314a6803b506b0ac33cbb4800e6800358000280000800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3817051596) (instOfNatNat (nat_lit 3817051596))) (@OfNat.ofNat Nat (nat_lit 3817101580) (instOfNatNat (nat_lit 3817101580))) (@OfNat.ofNat Nat (nat_lit 4912842572102455237297285075891031227081778023068126202374323542330246998233979915001686108297540027898256757137325745233043528135501377547297029815973230451354824820562466923772139245319965302349032110231969624033299427371599719445661985820310657529683294130326663062698100569443876874047367109622364501212264350195624572171617127861228955552713733492490506185161504723058725149684508279266042975464166081536076197915528716231431594788967858446859671712090024716803461213933173603442965456361735796194781710936437473545973432948677101089349423282299777618407177170667451030057224199117340267271926826459872159509297904449996458564578921070937164304373675286151688014617121343813272466634941801273711329958994191620156769986688942006962301452147753485001298754726762392002439573441798038882525945762749898871220563268819338139801321805721678562844035804566966212241349853019810311199732874530307987662089551942875677972906274888790218416459364067867318820050619001037246586539562120873452755355289250594932208048738550707330775438304005568884972339737698981173940876836858386107871516419992471609668274076522273657983032963762990067754938728497650796765046128917222087874751403031353979435214036948862735956054659265441009749891984620425967097507082667512824241619079902226303360807126563811788653088409096381116741545364495188506046261094312244445807343080540335637158574785944449411863508014548231768788616741636371499766606639525110048736858425521133425347007973186126704373479067813761194813272740937400925795625097339594099624811644586122812685315604973467158500756654042047546982514455418038202543067096450652374392169549260957598072686448119964436377236704414476807141221952646492576912349972091396279057446335064015963281663677527278809618419868454287958159511204677154035581352384985661364079475679911900841827562657364906365303379020414467803085114090222997020311708835281758441833105185655131675303767295468784340160098901287978825796749020595075959335226194692294608983110776073924614560399596132185143982018353643873046286626495441543378306007780052526809325739434317198245533964287012550489194042654445630083543878262772963453386935092393351490811173676336023786339242454273342605789014219388397782679450344817266917114095907453947532796333461438934316835983945726224440965939976999812630148493432017654365410942628189756974944120174899193508986041776279893751112650377986720048727145639534089835603042895225421976758501226537688815766549640790337277670241889669752072844458917379499683124221757088899535141089306136514402839413895265598803576574030939813644325230755958204340056569324193165428269584772555755829767133309202572775805651909784565774603703058755829411397068100310707252179243279812282113327348561267667551782639664569425897432930183144238273825944998001412293883925621579964677557935278442874037724518870563793684609577650473911018112565669171482462384538006479839957823616241102321222571755533537788026264714845888393253862622448309921091163684103387768216845761349134679573585034935646945774508891499210861296074307685135150661012258112337044634752641246966179658738413689834324950055764610831354179166334926770503546700243718224244701267479168099672227549828040681295392717236906033111879856478605034061771731048740629254767198777803098380373535129927608066807215653178631672549783321374854213584941583801776946577394486612020048629462404957713576038513110328543097049322256697505659098509251714078541550915782750792788001682077974057734237389107103922387635879381356279945725738918275461527449787839470922028160717074225791878197105806780106469057387406053639322431288426775189476027476146595381366141016109612912585657832705510283517227509003562418921869467480422441127154555567441395915521160840216576) (instOfNatNat (nat_lit 4912842572102455237297285075891031227081778023068126202374323542330246998233979915001686108297540027898256757137325745233043528135501377547297029815973230451354824820562466923772139245319965302349032110231969624033299427371599719445661985820310657529683294130326663062698100569443876874047367109622364501212264350195624572171617127861228955552713733492490506185161504723058725149684508279266042975464166081536076197915528716231431594788967858446859671712090024716803461213933173603442965456361735796194781710936437473545973432948677101089349423282299777618407177170667451030057224199117340267271926826459872159509297904449996458564578921070937164304373675286151688014617121343813272466634941801273711329958994191620156769986688942006962301452147753485001298754726762392002439573441798038882525945762749898871220563268819338139801321805721678562844035804566966212241349853019810311199732874530307987662089551942875677972906274888790218416459364067867318820050619001037246586539562120873452755355289250594932208048738550707330775438304005568884972339737698981173940876836858386107871516419992471609668274076522273657983032963762990067754938728497650796765046128917222087874751403031353979435214036948862735956054659265441009749891984620425967097507082667512824241619079902226303360807126563811788653088409096381116741545364495188506046261094312244445807343080540335637158574785944449411863508014548231768788616741636371499766606639525110048736858425521133425347007973186126704373479067813761194813272740937400925795625097339594099624811644586122812685315604973467158500756654042047546982514455418038202543067096450652374392169549260957598072686448119964436377236704414476807141221952646492576912349972091396279057446335064015963281663677527278809618419868454287958159511204677154035581352384985661364079475679911900841827562657364906365303379020414467803085114090222997020311708835281758441833105185655131675303767295468784340160098901287978825796749020595075959335226194692294608983110776073924614560399596132185143982018353643873046286626495441543378306007780052526809325739434317198245533964287012550489194042654445630083543878262772963453386935092393351490811173676336023786339242454273342605789014219388397782679450344817266917114095907453947532796333461438934316835983945726224440965939976999812630148493432017654365410942628189756974944120174899193508986041776279893751112650377986720048727145639534089835603042895225421976758501226537688815766549640790337277670241889669752072844458917379499683124221757088899535141089306136514402839413895265598803576574030939813644325230755958204340056569324193165428269584772555755829767133309202572775805651909784565774603703058755829411397068100310707252179243279812282113327348561267667551782639664569425897432930183144238273825944998001412293883925621579964677557935278442874037724518870563793684609577650473911018112565669171482462384538006479839957823616241102321222571755533537788026264714845888393253862622448309921091163684103387768216845761349134679573585034935646945774508891499210861296074307685135150661012258112337044634752641246966179658738413689834324950055764610831354179166334926770503546700243718224244701267479168099672227549828040681295392717236906033111879856478605034061771731048740629254767198777803098380373535129927608066807215653178631672549783321374854213584941583801776946577394486612020048629462404957713576038513110328543097049322256697505659098509251714078541550915782750792788001682077974057734237389107103922387635879381356279945725738918275461527449787839470922028160717074225791878197105806780106469057387406053639322431288426775189476027476146595381366141016109612912585657832705510283517227509003562418921869467480422441127154555567441395915521160840216576)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece169_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece169_q852_oai
