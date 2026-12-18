-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece648_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:46.681141+00:00
-- url     : https://prove2.me/submissions/7cb6d6fb-bc2b-4e0b-b771-2eb6a7430a51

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
private theorem piece648_q852_oai : Chunk 34854896232 34873674948 :=
  certify 0x13461916ac1ed9a123ff9602a3a87af0ca4607809c7009e92756bb65abdb8045be25cdc6b3d6102450305a75a3d858df5b806671298c2d30be66deecd007b01f3e76fd2a548618057ae31511a381826c8b142d9021c1669eec04585b784458774707d169eefc00ea1c7d9a3d5d6d561648049edbced48538666f6c900e389997a82d3ef47a065a313576ef36bd3b007f24d962fa493b17a00c80b780ebb29cc35f4aa53034fcbcc8a3bed77614bf0dffb45506c73a2b34c019548add227f865c0d6d2996ba248e9c9e1d7440224073a67362d87469fb9a0fda44777b9c3f3c064a82d5b94b5976e01814024472bad9163586d000390001412190b81c35d945a9af2c0c51c4423d9d0e7bbb18e0654fb0a7a88c6d0af403fa5291d47203cf0462805c734d61051ed946fc02dea8cfb12010f9c808758a1372bb51103d021953449734378572041ddd8b2fedc73d4d040d188905852653eec88604981085a4142502e40204270140648be5411f3688155c5072d8ec0bb680033800071dec69446e9b7ced3ee4809e1e30b74dd492d1d992c03164b72819330cd77e648011ee97e57e28be52fc5014c722318b3cbc8e9ff92010309d43407dd61dfcf24002e6a805e2f55993c62811f3086ffdc3c820bd00c6960b148e04dc3df80e769b9cd5c9adbd5b0c06060171bc21ef66a46b302fcb01b24dce7286aa097203030033a51c42dd40bdb801db38452f0dfbe8efc00c3133aedbdb3c85e80bc7996436b21651990113c0ccc61b45538010f3386014e31bf926a248707c30072344a88645bbd77a02c4df5003bcef15a04ccb005319833320aabdf9e1802bff27c18deaa1c5b7fb4ad900007a8dba0531597a1baeaf9e7d6e67160a2f3c039ce5b2572e166f000630000a1d18d417b6f1311522c900e85615ff9606060f9fe58038cad8944931673e8412c03d523c38dbaf6c6b208075710c30d2a7ab1c70c0da861742e5cd25d9186003feff5bdf6e270bd04039638c5db47d8e83d1f96065d3d32112d36af3bf00ee47cc21af39c568ed9200aff79418a5176538d3240981a5e376089ca0ee0805a61526f1fe6652e4cb7ad5037e6620d77e50b69e40017c0001b31953894b326bc63ad4b004439b7cbec4e521c66380e5704b5e1c426034c992c00711f9415ff358dd78602c47e4b6ba0eb557f3140d8298cf5ad22f0de60802b7791dbf105f433a71c0c512780f0c370fa0e0802a031816bc23059afc03e65266973425ea56081e4ea78eb8f715deec0f4e0f1b0c1481eff862803f7cf2ad60b208213d1c03cf058f8fbf98b7e0de4804a2fd2f5e3610cc3d01d9e16faf65a5d3dd80633e9a6480ed4212fc0288072e3d80056607fa871da4157774bb0355cf6d54c6bdfc7df80c0c0351ac6752455956def32215c41dd497ee7a524019b6d0ea4973e01260805ab92b046237f1e6cb1c06ba14cee0be1c8d7604001640000618203de179d87aec0c703495cf3800b23cb5d81170ffdd900827a96fc0973f95f3df1bc41a2081b9f444f79a14722cfc501012c0af93130e505239202bc4c5ae9e8e6e69585240c460fea5ec30dfdc81e2519dc8e84586dc0f9679d24066fdd8de80447384798228f3500a55c01828967f55c6e381509fe75ff67c144ec08002a7fffee00d592bd676edf3b879600fa1af7e1296301da6fcb0084f41a56df1258810a380f22893fbde6a89aefc097e49322e5479c0e6860065c75645507809ecf14043d9e9a6e821eff060802576877fd605ac4bd00fc84c60cdb009b95f8181b732735ae0f3cac100e91828aee2cd0193820289488b3d14ada02bf007d953f63407892c38e3804d155d550c2a52aec08b97882658fc23856b8e029598f50fd01f77190400c4c319b2b1c6d9e15e4804b45fc2e1139e8fafc03bf79271979378f5c29d9e060d9aeb1236aae4da6d0a5388379e2c7e38008a69ef8b719554ef0c03d806842acac668cc7ffa72c80b5248adf9f202138fc7e20c6da39890f255e9205fb9b08d1ca2b38800287fffc8002680024800098000080008800068000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34854896232) (instOfNatNat (nat_lit 34854896232))) (@OfNat.ofNat Nat (nat_lit 34873674948) (instOfNatNat (nat_lit 34873674948))) (@OfNat.ofNat Nat (nat_lit 93084406875334375991971930699657119150845765569814544832648369114561183232763970164285880306971415418093607922534124682575141082243875171729554828783390789409014334099983635202998268887019162574628534988057457986811345379803317755579275879541055058935756256218037638650599271554578916015479259695844470524508372479825479721404446692279503168610967748906344006531671613555678176969357714617972942929962554834922363587017065756799754202529296008517788700990043092809973752646506503238679408160105097481130602840908277027284914345214422804377136091564212799906505126314906300050298983445077759225443180419080827411613895205365044770581604684778923529553732221962730085742366065954792835416624692241664549628708610050647507435794854611836405768847694063428856160957473713977443327979513299589694895229252992151657414931290530912664196767123233031848707227812388077779407884812662904508584334935904350221898582255139440027737700957636756429074170786699955870214891425232079233008665627227546926817920660494783534136488643438567930018247293585168162264941783852194020598235015943666538475210168118333104024440087076017681212420766280639316062879080587021226485897277874014969321772252155743893922320424033267591014681498960030328643947485612829723647304773355201149756738811787349427545347650673674873153020569003520643937992474425080863183687958294045890477809852672902207742607144606499601344316432758864209125113265163004250037825791755577486504961388786753512641628469094123711197074620690546299623120525700594192917132518824801716117107478416071195342536527629492423213362016294282122486006246955991287380063054979951575567864782442114097621106915592550256367661152218040145949592716407762703895402689241939386000490049800221514103517113426038717841008672593190604073180675347497214113608415046675143057094215169007678940519352020783843806062979301353043130530065005222516503020073461446112677115763579726900295201050919024031609651132891804827457180677559596780782185839122034269071499906653679426905694213988564886797118633245785566029556170748574650901097422155715711913147619300018997895598929861937576798426095395622847835346025172439870235016267331170847539520638206560942161128271559587371953192846103757933938217967991021120093328547449079185560079415102773488261994097412096908350024451818120936226041797557629703729396756494274232186434550229112285465236226155797117067126055841589271385555040171654639589044513840520384426607683765157436339347743203414389761061353202905566474092309703648473147840308509032934538195616120061203390258332756087192589613432634664713207453349770614376616093815847728313896450962696616298447917402563404966928285129314595563408821903889749827861266437638380918323458838520184894910777319814722021185693039512054737089810654013515602913088552281127965744953620825732989046546979820577015667832306678229030545975874480631022341299470445221844780684397484600467621610003569254408623350797253059299840804191128564800870311246043295110222122418085234178842680063778249374468672241788173007047521237885169603433820652541021682596305292621522084447278268823598801790437227185445219990513790277072998058206387041033480867429649210420743946512136472993923999110947766455113025352547372099311306444214015046144138004046616606335910330129404285962980353070083644232322162794780551787505560382324475890754101754752179593510984288351246443169217180331717577415830616387635099458651880670162708797886030049069033223612374532130027460224483616516190693948626315407926343474006932490330427611223407132922085384) (instOfNatNat (nat_lit 93084406875334375991971930699657119150845765569814544832648369114561183232763970164285880306971415418093607922534124682575141082243875171729554828783390789409014334099983635202998268887019162574628534988057457986811345379803317755579275879541055058935756256218037638650599271554578916015479259695844470524508372479825479721404446692279503168610967748906344006531671613555678176969357714617972942929962554834922363587017065756799754202529296008517788700990043092809973752646506503238679408160105097481130602840908277027284914345214422804377136091564212799906505126314906300050298983445077759225443180419080827411613895205365044770581604684778923529553732221962730085742366065954792835416624692241664549628708610050647507435794854611836405768847694063428856160957473713977443327979513299589694895229252992151657414931290530912664196767123233031848707227812388077779407884812662904508584334935904350221898582255139440027737700957636756429074170786699955870214891425232079233008665627227546926817920660494783534136488643438567930018247293585168162264941783852194020598235015943666538475210168118333104024440087076017681212420766280639316062879080587021226485897277874014969321772252155743893922320424033267591014681498960030328643947485612829723647304773355201149756738811787349427545347650673674873153020569003520643937992474425080863183687958294045890477809852672902207742607144606499601344316432758864209125113265163004250037825791755577486504961388786753512641628469094123711197074620690546299623120525700594192917132518824801716117107478416071195342536527629492423213362016294282122486006246955991287380063054979951575567864782442114097621106915592550256367661152218040145949592716407762703895402689241939386000490049800221514103517113426038717841008672593190604073180675347497214113608415046675143057094215169007678940519352020783843806062979301353043130530065005222516503020073461446112677115763579726900295201050919024031609651132891804827457180677559596780782185839122034269071499906653679426905694213988564886797118633245785566029556170748574650901097422155715711913147619300018997895598929861937576798426095395622847835346025172439870235016267331170847539520638206560942161128271559587371953192846103757933938217967991021120093328547449079185560079415102773488261994097412096908350024451818120936226041797557629703729396756494274232186434550229112285465236226155797117067126055841589271385555040171654639589044513840520384426607683765157436339347743203414389761061353202905566474092309703648473147840308509032934538195616120061203390258332756087192589613432634664713207453349770614376616093815847728313896450962696616298447917402563404966928285129314595563408821903889749827861266437638380918323458838520184894910777319814722021185693039512054737089810654013515602913088552281127965744953620825732989046546979820577015667832306678229030545975874480631022341299470445221844780684397484600467621610003569254408623350797253059299840804191128564800870311246043295110222122418085234178842680063778249374468672241788173007047521237885169603433820652541021682596305292621522084447278268823598801790437227185445219990513790277072998058206387041033480867429649210420743946512136472993923999110947766455113025352547372099311306444214015046144138004046616606335910330129404285962980353070083644232322162794780551787505560382324475890754101754752179593510984288351246443169217180331717577415830616387635099458651880670162708797886030049069033223612374532130027460224483616516190693948626315407926343474006932490330427611223407132922085384)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece648_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece648_q852_oai
