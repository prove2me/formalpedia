-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece564_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:57.699654+00:00
-- url     : https://prove2.me/submissions/c42ec255-8f42-41f3-8b8a-ffc966839bc2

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
private theorem piece564_q852_oai : Chunk 26785074552 26861498861 :=
  certify 0x30006b0005308fe23911c0001ec1a52c0bed38f9530e8991aba281000990005fed840c9b55452965dd49030f256247f90dfa526bf9a0400284001a7611e7f1b76b117806dd3408005380039bcf5e136e33ed907798e681000af0007da0c08005b800437ffe97ffe28002a800298002980028800278002680026800258002580024800238002280022800218002180020800208001f8001e8001d8001d8001c8001c8001b8001a80019800198001880018800176c5784d743b6ff04e1996013ed035c6699ae4898fcb037f8c51ebaec3bf57a0664727dff20b0d33b263340f2c4a224d93357b268601933ad85b61772bc0fb2408002a800163484c6826c0182d774a960400194000a0fa6224ac6b4bd01f544b002befb025f9f189fedbe581c898c761b5292d346149021c9baa8df988dd126180b61b1d511f2c7c55a31c078e112beb66086580359602d941cc14d07584044c700f2dcc4fa0985b30ccd920081ea43fb0d7257d4c3016b20a0fa60730a62ea381a1937b4ba12a7bd7f0c0cc36c4137fb676251a8e04001bc0009b277561d4f92336953c4b03cfdfe4d0c104aa9c3f920494f804b271171d45312403a1a4aa0662f0d1b898e015d06cd39e024c1649140bff76880e8636a36a18e04001d400090336f2f67784cdc01c303db74d08a385d990eb8a027e6d1e9cbf2036fbf02000f600042e25970f64a7c5dbf7065805a99c77769d846aac452c03d208f10d4dbd387ade48191a507cbbaaa1812ec500ce16c03f0248f7e138a01efec3b4e39774672f140546fab10bfa58d6af8607122b41c2e1393c7b4302000fa0003da8fce73d588cfdc00ca58126a0d688bc607e257fc901c5fbab5f6ccd809e963807843cbb3a164c6301472c0f1f28969d0bdfd33d78e0074533cb5edc638a85c7013faacf006514e6903638112c70462eb8129576c501cbae50a7ba5087e8e18066806d45d4f53a8e10c020beea29dce5b56bb8601f8b46a467a43e08dc300d8c7e03305b6d59be1810007f0001d4c6e8cd75378b6b530c0d54c46db404ecfb058ee681000810001a2dff9065fb6b31f54772c031373191c35722fdac59604f5026f2f750af67deb2402bbd0536adcd6a8b05648052d161d650c764c8cdc900438384988bd35b27a02634ef22e1630f6c3f02723ec229eed6ebceb8a05b1303201a188339bf140cea518d23a24b350e080cda98c31a93ec1bac10099acd5a3a9f52597a0775508c56b92c8a132c70295a9ee06e53f0265f8038137812346f7266fc08004080017800228000980005800028000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26785074552) (instOfNatNat (nat_lit 26785074552))) (@OfNat.ofNat Nat (nat_lit 26861498861) (instOfNatNat (nat_lit 26861498861))) (@OfNat.ofNat Nat (nat_lit 144845057344153792026721085024029358941790566300723425645715993562889462381837479790273481879436599278192280106893820194390755139511612814929103063289707701396216018800626207866570347947026363080283018913243381072896702320681459724251536092157338519365165263205341477058418714076048396620573166252458770944478469756726625929306933845459465197864585919772973037996483229939532831644741898048763084278699515079214652844598366751654199244036053861283246644492939526541210395447387885345990631746023220189121472048347080199307131552716938963405224165062470999542026512830994776803478921801975916066452035629640979897206961232594279161049629721270109335654775233616017586444495897060342140315760705001060686484961385136989092457060627616967446742979728850329026475051809592090952764327664800242474116081100278931308745038889528668235364065726225536259221996654349601000490334072330279923799968641537982096652155281534395714962126333679812062818065236973700140364994202638217135633051901269003319896670784951929424561460238833569492842439809609379276362215357385053510310110773606349432282174351236795766580671309058411035674828364437295820434077513605230047715701875345180140411201009179417408692624024619333684611627580984521586798017210067475071458999663782458643566041685627660228171557696821446874734334978453102273060118493154344342264710622162137147440654848439361884976389490992654570004677356629579616166069822205409517018576237754858187198128917517080298564392818130693361144783165185625536145941313280831267038411546191012118099566877206585704135133309882934934456466961256511638538713678553762352581913965136248578335743035966178223470441138194070151099740579598680642500441794135401857455257327674148470840752203276754283636648679988559727726827111892928857823294821192108462625178354020783274144094750486694415408116069575005598523634444687328487892834346214212411700002038230052890667696578354939030413341867114503711805031274152979270178163850948330302993400406715194669232546711944697723980284225677816069964872764976170647167098960640413765131880036617754263402516114746043953055899052233009135984610719473893673101251614144176030937832859387149013392836401143247180027070683085107544674837581254641121034208252897454463276229069373446) (instOfNatNat (nat_lit 144845057344153792026721085024029358941790566300723425645715993562889462381837479790273481879436599278192280106893820194390755139511612814929103063289707701396216018800626207866570347947026363080283018913243381072896702320681459724251536092157338519365165263205341477058418714076048396620573166252458770944478469756726625929306933845459465197864585919772973037996483229939532831644741898048763084278699515079214652844598366751654199244036053861283246644492939526541210395447387885345990631746023220189121472048347080199307131552716938963405224165062470999542026512830994776803478921801975916066452035629640979897206961232594279161049629721270109335654775233616017586444495897060342140315760705001060686484961385136989092457060627616967446742979728850329026475051809592090952764327664800242474116081100278931308745038889528668235364065726225536259221996654349601000490334072330279923799968641537982096652155281534395714962126333679812062818065236973700140364994202638217135633051901269003319896670784951929424561460238833569492842439809609379276362215357385053510310110773606349432282174351236795766580671309058411035674828364437295820434077513605230047715701875345180140411201009179417408692624024619333684611627580984521586798017210067475071458999663782458643566041685627660228171557696821446874734334978453102273060118493154344342264710622162137147440654848439361884976389490992654570004677356629579616166069822205409517018576237754858187198128917517080298564392818130693361144783165185625536145941313280831267038411546191012118099566877206585704135133309882934934456466961256511638538713678553762352581913965136248578335743035966178223470441138194070151099740579598680642500441794135401857455257327674148470840752203276754283636648679988559727726827111892928857823294821192108462625178354020783274144094750486694415408116069575005598523634444687328487892834346214212411700002038230052890667696578354939030413341867114503711805031274152979270178163850948330302993400406715194669232546711944697723980284225677816069964872764976170647167098960640413765131880036617754263402516114746043953055899052233009135984610719473893673101251614144176030937832859387149013392836401143247180027070683085107544674837581254641121034208252897454463276229069373446)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece564_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece564_q852_oai
