-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece720_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:50:25.91838+00:00
-- url     : https://prove2.me/submissions/2170220b-9af2-48d4-92df-18bf3a6ea285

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
private theorem piece720_q852_oai : Chunk 45209357252 45252503616 :=
  certify 0x177e3977ee3d8371b6080113da2589ce9e93afc0c6a45aae076aabc4608061c6456407deeadfc1020002a0000a0007e00008c5cdb6df0b8cf71c2409a027df750d0e38e7b2ff52403dd1062e89ca11a0f78e055cc1d6d8f35960744c700ce804ec84501b885618021742b083be7a55efc01ad74ecb3096ceaed86070d31e449bbadeacbc30243a1b8dd526bf9f7a066aecb0bda7bfdc47040dc353057d6db3b7fe0806895e375f09bc2b8300cd02000820000600086000076b1bef3d8b0712f87f9206446798fa63bff189124b00f4a37c2ce7eaf318586580a0c0e3cefb4f28c4b0ccafe481e6ca18ed4075fd2041c901ecf1c95f26b0823266381a3cf9126fcaf1b5009a83a1e1238eea97a026c8095f884b8944f40c3553a5308c393e958606fe4d194e322f50cf0407d1dfa25b986d7287e012ba4655b89c68fc188cb021607802d87adebf421800c90158a49ee1446fc0287b4884282528ec9b8e681ee828653a8a49cd5b6b2c08b898df923a737ade80708d904a97815580c71c01679214794187b6e01eec43f0cb04ef03a24700e4257fb0d65014f7a040010c0000c0010c00009dd703c23426cdcab887340cd3db63954c02905e81500e97b04a496aab87c9035cc212ec00b925c9ff92011fb4050d1185a122a7240c56c236bbae2b4a1346481dcb7087e86a97f94ec5014180312e70a290cc9a6f30c0fa2a45b3b5479fdc81bcdfa6102823d8b902f7379a12fe1158ddf808a0a506b2aad229cfc02c3aa22d1c805c66386073868c186924276bb001ab94caec0149085df92010b4b30c27502742bf025f97924896e783dd81c0ce5939faf69570c1007dd59641566766c4647869b201d3ebad64f7ff223af9fd3780f394c05d85f801151d50d4b2bdb5020008600002000860000027bb616f8302a303e5e580fc221050a696cd56ba72c0a212bf33b21c735efad96069c2579de020fd557ac700d36d9838c064935cf6381cea9afad8c2126199b1c0f09c052776eb099f862818d9ad1c7d26f8e61f0c08b4ca09f6fcfd6d96081ae78aac92184467cc1032b8b6850829e034df80485b3850a1a9e40ddac900976cf4c2a314a2188200a930a1a2310e6cdbf0272d959d49f3d6205ebe69e676cf311044300c6b2b4a5fea206a0093da69a158af03240315d3031253d1d22d7577d00043000010004300001e4692dbde414b4a90232c0f2da3e2020f6e6ea11e4800b75ba0f94def0e9431c0cf54cab451e487f120e481c202e455c2c6a9d988c90038c1c4abe4239ab73a92011d13fe023304fb0343006626d96cfab8b259f805a3397d0c19a68e14c50057f0e4e80a2cddb81ca892cf89be96bc5c1017a355fa9dbfcad0b8201f8713a25b9f983bbf03ce5cc6c7ab13b0f4859201a85caa3314f7793b040f4b88fc83fe15b1de80c99668faf7af63bad51c06bcb22fe986269278e280834a4a6415a9014180a0c021f1029809b15cb5e80317267ee2d18ecc36ad29d500e3113382f4371971f40010bffffc00103ffffc7928d6b9b68feda6c303341c984eb4c7525ee092047da4fc5121b73d56af240800208001a8000b7fffd80002800008000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 45209357252) (instOfNatNat (nat_lit 45209357252))) (@OfNat.ofNat Nat (nat_lit 45252503616) (instOfNatNat (nat_lit 45252503616))) (@OfNat.ofNat Nat (nat_lit 238155202249666743826228888888704628864073988290055879374907937706218452908087216694336239209023578726472019196118389656473738596002132866560710897667973796424458727912549421323281506209870641684465770321801520969469920501277522889907564305040824056844132483244048811147001578998018404559660607790994402539244867991032362436223961447359554591824877469162402141540906464541253179664527538960326102930051824863071699221257673643371443974963517038578353017468582287523345757519225771330752706567556673043992127749349012262088312650145657302143031333344822016886980806479584925560982501966375277943818310299871651299984105501703232169275541325798185988070976300355429237864177089090965301330122099101759010511793891096337804917677261226663368590788551011012137634221646781399865078374582191505423172290823420772696465837803810013673070317404097331311625576192477174788910940360700685447822201695113328124573917649482087278685993257315697285114786697447581294332244637895796329060815446792499574132739695672952631587617038325542732794903094919159014145994629871595446776628635901480740577319524398622551865261309658542783688043179573897459251045506377562011306551247149418021629682803464494031874316694180824765349749785127782098762642510101500312809252856745869076235638779980648711751914198763774790165165315505255829538892717402301299489181569242778596660466024099433664202916097760833969293252869207524137967970648127216098003723908855491471784062704398339652524184326946020422709723678581532304501992931668160956128629333375631298491925737121387888786107685836274794230725915330873469629879548207313832863506301006041158229621199220052994357363533158262899512007591791679859556323141932034337568675700450730336887668928841001758705477287449970437255078453269350191112015844193969999045468281835731544886660914384790734537760664416558268230905404052885651189868201137287255000868793796550258588200446344856024634383365864357953802355431475342575686330502862674413881670996260147328661894692580024967350690157984340818530580317132392811792231508051218035005298452325773831036650748414869167845057166990568353233200359690330732379001467259893237182754243160834183002125622027361874411301297300099757013278056057062714364304698557490689621726156807853336071966380158598579379532450265156584927955119761732050733803462312038595035284917261954545092376764019268789414308609574106390416404038197517811572152158411062434698028187729894838543259295079197524262084184034996369374059207052788923840964185576061256437797603575932208367034623264674672164809437798587531156558919378773327657683409893482525497062065071340731190031720132703920993364347580035241045049927192261914771220921467505434387175279129901124629090569110059301131964330490444977794804327383051) (instOfNatNat (nat_lit 238155202249666743826228888888704628864073988290055879374907937706218452908087216694336239209023578726472019196118389656473738596002132866560710897667973796424458727912549421323281506209870641684465770321801520969469920501277522889907564305040824056844132483244048811147001578998018404559660607790994402539244867991032362436223961447359554591824877469162402141540906464541253179664527538960326102930051824863071699221257673643371443974963517038578353017468582287523345757519225771330752706567556673043992127749349012262088312650145657302143031333344822016886980806479584925560982501966375277943818310299871651299984105501703232169275541325798185988070976300355429237864177089090965301330122099101759010511793891096337804917677261226663368590788551011012137634221646781399865078374582191505423172290823420772696465837803810013673070317404097331311625576192477174788910940360700685447822201695113328124573917649482087278685993257315697285114786697447581294332244637895796329060815446792499574132739695672952631587617038325542732794903094919159014145994629871595446776628635901480740577319524398622551865261309658542783688043179573897459251045506377562011306551247149418021629682803464494031874316694180824765349749785127782098762642510101500312809252856745869076235638779980648711751914198763774790165165315505255829538892717402301299489181569242778596660466024099433664202916097760833969293252869207524137967970648127216098003723908855491471784062704398339652524184326946020422709723678581532304501992931668160956128629333375631298491925737121387888786107685836274794230725915330873469629879548207313832863506301006041158229621199220052994357363533158262899512007591791679859556323141932034337568675700450730336887668928841001758705477287449970437255078453269350191112015844193969999045468281835731544886660914384790734537760664416558268230905404052885651189868201137287255000868793796550258588200446344856024634383365864357953802355431475342575686330502862674413881670996260147328661894692580024967350690157984340818530580317132392811792231508051218035005298452325773831036650748414869167845057166990568353233200359690330732379001467259893237182754243160834183002125622027361874411301297300099757013278056057062714364304698557490689621726156807853336071966380158598579379532450265156584927955119761732050733803462312038595035284917261954545092376764019268789414308609574106390416404038197517811572152158411062434698028187729894838543259295079197524262084184034996369374059207052788923840964185576061256437797603575932208367034623264674672164809437798587531156558919378773327657683409893482525497062065071340731190031720132703920993364347580035241045049927192261914771220921467505434387175279129901124629090569110059301131964330490444977794804327383051)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece720_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece720_q852_oai
