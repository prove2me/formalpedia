-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece275_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:38.105958+00:00
-- url     : https://prove2.me/submissions/5552e55d-319a-4b26-be4a-f841d7df2374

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
private theorem piece275_q852_oai : Chunk 7702158556 7703279352 :=
  certify 0x3ab1e60b16d95ccb3410327c186092a142247a05b853451e1638967d040a18e36d052769116e081192730187c09002a17d2c0d8d0b86cc2b1fb6e074e7dab321c2ea6e40b0be08af86adb41c80d4a17b568859d37789d727d902fd60e31ce538795d7d6e240cb862ecfb7fac501adbb4f20089503b44ceee98138c76bfd0174f0b8f7e71800801efcde7c6e38158527734887337e6c1019d3a596956caab4e7542780791cd1e76e9becbba58738f0c7ec0d1accd96062e1f683d8c3db0f1903efddb7c88ddab044c6b89c5e50cf6b18989000799f26e2f7e9d302968104a662d33db7dd2a128c6fcc3785ac3d2c0aa87a26ddee4940f287ce36ceb6b0de3ff9ef27f881647ad808fe37b43f23c54381bbaa02e86cf8eb1c546d3db28293fd44a6c6a275cb1bdb7205aa9acd6a9a8ca5489a56d62c4b334cc5d15538166afae0662345b7332ca05bafac46e05b56540bed1e63812f4bda7fa7f24d3903105be3e50d702caa58a019f658a2fff396b7036ea4158b7886555d81561c04854cbfd1f2fc0bb17a3efe154c3064676681d52bd7940c475f83d0204a4c9f35ce3cf6a3325805fe5a2649803f94bd03752210c51b3cf337a0540db4eaf3c04787304029f53b474767f3a97e05244c2f4ff19702cf040ee858b6cc97af07720817de44762cb7e7870c1010121d36739c7dae38205b8b1084505a1d76ac3000ad620be963ac8be8204fc919f2f35a83d5e4303e1b2893aa3eb2e2b8206a727f78eacf62deb430056339e97b1b1a53782050dc3dc94a3a249283140856c9e6c51007d148628122cabcb5230f6a4ccc50283629c3271aeaf62b8a06419b6d2bb3a798243140b66209576120027bd86023e13e49bc6a478afc3001b726e0338ec3b66820573f58987afc8f5d843025e9f1c84a0e4264c36381c23fede3ca7b9ee91c50200a02d4cf1edeb1ce180d06ea0796a6b844ad4502f9bbb31cacb4bb310e38029a52b0d2fd1aafbf0c096c6fb015acabd76062804e2a38c3e826b58341019aeea4e921920a6f1e380f1843289bb0dd463bf1c09d94083bbde7e8af9628074012f4506af6552cf1c05bc78b18397b006a718e05986b59bff83a87237140ae2d2e70ad529b7ab98e040e2f2295e0ad0e87052408587b0911c8e2e6fb8e480fba514b5bb7f7a416bc902b6ac398c7e8797828a3810eac54ad3c41413471c900b5630534dfd0b11efe381c2afb769888ac8c4f71c0667de8301b24f9767b8e011ebbc6aaa9efd0bac4701adeea9cef26b10498238186ded5ab3b3081e0311c05c13f8d2d4ffafeb6de480e9c02a97927300eefb1c0a6ea004b8499983fdbe48080c0b9a76402bd625cd47fa4818079d2ed55f150a815c9018017fad096cfa047259203d6b6852db255e059b7240ddd8719f87462d6560810ffc13bbf91c7e26dac900facbfbaba8087596ab92051e1d0847752c8693b52405527e1751c5c9c7edaa4815cce65595b17b35aeac900defff06f8ecbc60b6b920646a57d589ad6a166b47025a77e50b7d8081be559202df436801d754ab2c04703173f4b608bf2fef548a0195c795fc06586bfcd32406f5db147ffb4bb470864810011afffbd001b2fffb9371e5a0a9acd97800d3cd023b2e52c5b8e9a06f2e381457049df56a94130fb1c0800de800c97ffeb7ffe780002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7702158556) (instOfNatNat (nat_lit 7702158556))) (@OfNat.ofNat Nat (nat_lit 7703279352) (instOfNatNat (nat_lit 7703279352))) (@OfNat.ofNat Nat (nat_lit 116091073767204779169486301072827165415337732065987855278211321598749845153128086883765981696887354878836389354127314532591541623750138705409598011137216432068957587676067440339966918530690583698697339085873915636323853794384629992104437440469815630600553375696442245005383857620155467904927906560030097910765750460625570231443800978659590411840866986284896362564071261343291177282874050183907275971244471618737245269601439278227450015994068457968844159033405340445893313815307747579978436608613534482313256743932216482576927563515099715525439719670236878592881038964615750496571522366653406746746365581059192451167619038878735294278374703655184564274092772641587799968726969083411116299217285062632972198221029750883981524667692461909670397491469111512986548938944474911176490495728212984802077779412631987098646287984941943607439930369604210743603105039065090387481199976345130519372457149597063358293025207398426628350260979613299625967126545854935519277897640789094625045519924994773649561476452889083316404054283637033703388376649119401510839443499866323905917374503383600697750223255701781129862420169581076450550635817522841700263109580315928392182614955239271287970790585871193393373663222039398114763944977631947128179987600377238428401881714852568844052292485885091767481862342173241768156192050973269744659896364379554037542841986527678901364211598755602643439426862486799705478255061876497191764904908285069178181281161650126764222880270437521983031487651564643059429344320474771111741973770812865422600493360852780534172126599468084886291530165895886590110725344306255253817289615489298789171109000311293951096360075566916412162441046593840249689720921495181967472643300064982083958700321170965607479551790539824670738716338857682053994073613258223513146447114198448500420745309392197240087467784949343435116630127154997509704991595077071444436959923007067109659075985653814923866961470019465352170856774619298436563872780821065807416901423629328628706254934607109494211417879533967150104672126517442014008589328056702153855512422849787258090897465906606674452340007765367047102854963625172100816052793735143255338345152061695910360190412112952247394431838443419276880290539081209705627059766431585034465667571849492828547660209841706533133977723644887212645153999772494325239776748209355944475459853725835897021044212827712471685682104267266526446359369960252122114731179189807767086661690150579999787897761207698398007702422507556218312987335071817976054594850060186828267961654848111748725996207704843094354591124488933045348632856879489163766129697987334195978591786924431802362090147479863246181901469396113324798339154167055974126721310741105767674066101906777263200192776855003956006352055239550210299509148909070034699756331772476158595250071257030174531100644294433086992008502844313193693675783497519465424100070194600522291778215495892571348996722122751965073276560474113) (instOfNatNat (nat_lit 116091073767204779169486301072827165415337732065987855278211321598749845153128086883765981696887354878836389354127314532591541623750138705409598011137216432068957587676067440339966918530690583698697339085873915636323853794384629992104437440469815630600553375696442245005383857620155467904927906560030097910765750460625570231443800978659590411840866986284896362564071261343291177282874050183907275971244471618737245269601439278227450015994068457968844159033405340445893313815307747579978436608613534482313256743932216482576927563515099715525439719670236878592881038964615750496571522366653406746746365581059192451167619038878735294278374703655184564274092772641587799968726969083411116299217285062632972198221029750883981524667692461909670397491469111512986548938944474911176490495728212984802077779412631987098646287984941943607439930369604210743603105039065090387481199976345130519372457149597063358293025207398426628350260979613299625967126545854935519277897640789094625045519924994773649561476452889083316404054283637033703388376649119401510839443499866323905917374503383600697750223255701781129862420169581076450550635817522841700263109580315928392182614955239271287970790585871193393373663222039398114763944977631947128179987600377238428401881714852568844052292485885091767481862342173241768156192050973269744659896364379554037542841986527678901364211598755602643439426862486799705478255061876497191764904908285069178181281161650126764222880270437521983031487651564643059429344320474771111741973770812865422600493360852780534172126599468084886291530165895886590110725344306255253817289615489298789171109000311293951096360075566916412162441046593840249689720921495181967472643300064982083958700321170965607479551790539824670738716338857682053994073613258223513146447114198448500420745309392197240087467784949343435116630127154997509704991595077071444436959923007067109659075985653814923866961470019465352170856774619298436563872780821065807416901423629328628706254934607109494211417879533967150104672126517442014008589328056702153855512422849787258090897465906606674452340007765367047102854963625172100816052793735143255338345152061695910360190412112952247394431838443419276880290539081209705627059766431585034465667571849492828547660209841706533133977723644887212645153999772494325239776748209355944475459853725835897021044212827712471685682104267266526446359369960252122114731179189807767086661690150579999787897761207698398007702422507556218312987335071817976054594850060186828267961654848111748725996207704843094354591124488933045348632856879489163766129697987334195978591786924431802362090147479863246181901469396113324798339154167055974126721310741105767674066101906777263200192776855003956006352055239550210299509148909070034699756331772476158595250071257030174531100644294433086992008502844313193693675783497519465424100070194600522291778215495892571348996722122751965073276560474113)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece275_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece275_q852_oai
