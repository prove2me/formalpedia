-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece226_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:37.476245+00:00
-- url     : https://prove2.me/submissions/a349f272-72a2-47b9-86db-b83894fafcd8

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
private theorem piece226_q852_oai : Chunk 7558972716 7559563076 :=
  certify 0x2cbbd4838108c2c5ed25d9596c09dc8301f482d66b5e7eae3977c47cf3e687cd8f4d503c90e35bb56f59971fb001215b73b6878eaf9fd75640ec45b55fe6d1b26dfd3b62903cda40188d51f340fad294136f1888e8e080b79f6e9d696bc718a9873c0ec2f49e1cb4249a76f43d8ad1fd3a316d5932c0c15e721ec06f8be7602e08686cd3767f8dc2c835301de939fffd8ff19773ffb147578480d504e49015347c24066b60aed9059a0540f513db84e932da49da8589b02a98468a9205b28bc1b58d6a68ba11405513e2408752d3dfa369601dc70a119057aed6a540cbac18229ad22765817606fe5b54fe65bcf0c0c5628326261b4f42778895db74ec88817b8e57e00715d26b4d4f4235477fac979d2daeec81bd16aad935a0e2dbfcd56a67f2bd830e62a966e8519a282dbaebec4ed49d430676b3ff27025c6b09a06721be64ec87aed4feb0f41861d8c3cfe1819a5a8ff9b07c78967a72f4e91a158271303d4d73aa4d2a6f3eae90dabf64f65ef3c0de58be7b1d36a65bfc5db47c8425922fdbc702b5063c5094254ec4bb0c56beac0a810bc27bcaab78c9a5724e83fe575319e82f0ca200ebfd6881246ac3a9ed063142a3df9ddf67960606af6fd46deefab83c50ad79554c138962c595b2373f95b26218b24b40a1f8bfbfcf02a25a00616db1f5b778c86bb688ec09805a312c0a788c6dbd63c4c8fe873842cc629b718baaaee9ec16b16a50c2f68f4aefa1613881a8801835a11542260b4ecd42b5c671d09361d25258100ec3d2fcdf232d3d02ddc0bf9599b8d3f760d197b302019b983e11c5d2053c3eb546ac4325b7cc2f2532fd5ae008c7b73fbf31d2d3cfc94e7208f0d81209ee268162cb440d87d8a6094103122baecf23fc6adc491e4abf156541a6ac040e8ca930a9908755f61981f9389cd52980391dc565914d38dbddafc138dd190436e06aa9c4ba22aff4d40c1ab35e5c59f8521e766d6ae7ef2f24058a5247424d912c5c0f94d589651d828c402dec81415323dd469a65eebf0a1ff4f55f5aa36e06263b1469ac402558d47029d810f3a80571e9d801a39d03160c722649c500c63156ef0352b9b807464a24fa2241db900d526af9e68421b720731081174afcff2e40c495aae9676ca35c8028ca2245f40cde98b4500e7fa94ed0983b2dd81000a8fffff8b72b0853864d8754102f20e7c6e7cb756e7a0700b9f339daf743b75dcb01b54f58479445fc0cfe79a06d774e6de53bb9102e12403e9f5ee89003e631368e065aaa15aced73cfdc7b240454ac57c6621d5a862096064bb74571a9d16d045d4b03aaf842272749f55804920486dbb9b632f2d01a9b4b00ee00145ea2ce7792da9203372449aee3641942712403648b710d2ec58a4886074b62ac8532518bba1f240c35d7a9d1f6303b6f324812078c4361c56a10bda52c0a58a20e8bb390d14b08e04c3a0cc0d54b5e33bfdcb00579a58c3314bd946820172fce8eb9b5c60d6e47035660b975ecb165fea8a02ddc54d60e6480377c4702622d2d03393a8dcbc1e5812fd0e76f5893c02b614902d4e6f8ee125a24fdf8147393fb38882e835e6c9021d0b87fa7ddd6ce827920436a9341cf533275df32403ec28ca098132a3ef28e046daf9d2dd7cdb233f035eb9b59386efc2dca8a03c44f027de40e740f408b55936d5ec9c7d5f28e0698333d27ec9ecdf4b47022c51688772e73a1072380ade175fe8220ff45c1001fda137d0bba6d23a1819a8ee041281574513c502345012047628a083d23812ab33978ebf59eed6c5015605c3b7a80d93caa181119fbd17dfdcbc50fc01c2edc01fd7b055b68602357bfdb901a4d03b03f88ae3e55c29f2b921800f88301d990a3a9841028f5ebbede2c45056d8a0664206583ec361b0ac30050a5867279942cb882014575bc55a87b4fcf40e999c6d719cc1122e080fa0908375edb24dc0ae6b475be147538168601092828cf2f370b63f02a11b7b53c4e3cc2aa18116c24c7b61c25ccbd030e6acce92a8c41b816070617fcc2fdf6070c014ee900b2da773c5e810879f32bf7ef248b24500f1204f064673235f6181d586655a428be94ec0b1b5d41139c585cc1a28052ddd0d6f39a9eb3d02ba38051a736101cdf818a96b3be5c0b3acec0800cc800657fff57fff2800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7558972716) (instOfNatNat (nat_lit 7558972716))) (@OfNat.ofNat Nat (nat_lit 7559563076) (instOfNatNat (nat_lit 7559563076))) (@OfNat.ofNat Nat (nat_lit 61605757810565919768090062536331971442434616114770839276956229254473392208220640862169751227320974407022406303150017531475834927666231859535912935043093120586286700721348106651543395706628899005940320934802648706153446211832732975190929125969862826855882293286710649951065325606468032660094623243159643543697818575241277417828204671867126369155378134605378269482094251103465386339667784140789290605059218284592813047655209639290721014568413889710219640134998304178747905748689033293476467902284457117933218465869257141828754310908473407165258700326349491062434025315470599682333976668960438189272504128318840879034299374570704890154868144601017820301881092283075976151282629088350895960697992741988633309512753726312275975017236273121649326229526021571950589856981444326227703333894969745483704409652743139148139941173517919132879309076040665957577228736576913521849742264097219542926855526338289156364960336587110127979896935556104451456271912009851352876847853222749936834369564208000911753844196180964334902088932699355764414592360060901401581088860057040594080817052829378535030090756779175596257727718334308038882514213446619761068640869810750568098490498069031207261934555212980153462701990675043531231480642463314803590270773428548693062891606086207997586820100464741322537417543931740107905174490075518475655711125555330302513243264904947119783814658462821562360763295499100817383833203782209360234853630084509281602976013392122919837330384939798268997339660779201902430301635829117007265756714261485259742155930309465576914014599031920839925871787378291077749280637358240609332977311574393443326018576624350431890940480599269248270059383597667163087978625220557234781263167521718573935496470768854769260881224620777380702483804692483764416109497225715970113310541309249207257329959516629891746247637541562517697477670527874268416692121650820503851294727267877447429968791204260050574629518414539338017001311709024365583589225427135269568342787243991352445733852043557607468872145147029997396726603608924204771030221340267169678490516061823094829256985711512000418194939423107406054522886176519860232326243293907798259356121992566142503236454173318893734628170481408846876869734580919823101531817942503788236496966129560799685154500433473524074032867092382207093155666598208173531601199581288018423130938376877188502041303103640520586392945862544527597382658419551746104934899801086789015089034012988736600293683380518538611388915067758451468655784320924583144003687356529614816856321995416300369973244049740497129554793600084728810092946185983943114795502045672702769955892870474103419038826717605175990010525188314212347431436104066713782188399922105558736088894633723612680734383436078692311800746950040782156013945786741566936715404693811927412061120553625443155514238250512747467606410235066124291083123765833123843467776125990830254483762323093338003741319727101815344704223969112645119895575694628908436596148444923469373706040399466769651534079837773939327254954617466185715508503716652638758639866552765814820238753629760021247325534378086806580141789892315390064018814688305326114556242808317768406530921376372165176655112344515703674644654929628998002408951406733282342537662007680595157398875611863123818204848000612638721946473783879282279872350784108208448610199495269080055395623476920041663832629407423083830805964904378969296393716237912761422994122913637861400369979572382459874692234617000142218958627927558525786105026175817316328863692812395733897766561872876925744064922093865450092424426824814423512534447297824428351790810272019882244037722520625959925560148782904788162887615115067060577720856969377331278414918441429023746806761740288627181063912664546251678365037951798116992360458619453441) (instOfNatNat (nat_lit 61605757810565919768090062536331971442434616114770839276956229254473392208220640862169751227320974407022406303150017531475834927666231859535912935043093120586286700721348106651543395706628899005940320934802648706153446211832732975190929125969862826855882293286710649951065325606468032660094623243159643543697818575241277417828204671867126369155378134605378269482094251103465386339667784140789290605059218284592813047655209639290721014568413889710219640134998304178747905748689033293476467902284457117933218465869257141828754310908473407165258700326349491062434025315470599682333976668960438189272504128318840879034299374570704890154868144601017820301881092283075976151282629088350895960697992741988633309512753726312275975017236273121649326229526021571950589856981444326227703333894969745483704409652743139148139941173517919132879309076040665957577228736576913521849742264097219542926855526338289156364960336587110127979896935556104451456271912009851352876847853222749936834369564208000911753844196180964334902088932699355764414592360060901401581088860057040594080817052829378535030090756779175596257727718334308038882514213446619761068640869810750568098490498069031207261934555212980153462701990675043531231480642463314803590270773428548693062891606086207997586820100464741322537417543931740107905174490075518475655711125555330302513243264904947119783814658462821562360763295499100817383833203782209360234853630084509281602976013392122919837330384939798268997339660779201902430301635829117007265756714261485259742155930309465576914014599031920839925871787378291077749280637358240609332977311574393443326018576624350431890940480599269248270059383597667163087978625220557234781263167521718573935496470768854769260881224620777380702483804692483764416109497225715970113310541309249207257329959516629891746247637541562517697477670527874268416692121650820503851294727267877447429968791204260050574629518414539338017001311709024365583589225427135269568342787243991352445733852043557607468872145147029997396726603608924204771030221340267169678490516061823094829256985711512000418194939423107406054522886176519860232326243293907798259356121992566142503236454173318893734628170481408846876869734580919823101531817942503788236496966129560799685154500433473524074032867092382207093155666598208173531601199581288018423130938376877188502041303103640520586392945862544527597382658419551746104934899801086789015089034012988736600293683380518538611388915067758451468655784320924583144003687356529614816856321995416300369973244049740497129554793600084728810092946185983943114795502045672702769955892870474103419038826717605175990010525188314212347431436104066713782188399922105558736088894633723612680734383436078692311800746950040782156013945786741566936715404693811927412061120553625443155514238250512747467606410235066124291083123765833123843467776125990830254483762323093338003741319727101815344704223969112645119895575694628908436596148444923469373706040399466769651534079837773939327254954617466185715508503716652638758639866552765814820238753629760021247325534378086806580141789892315390064018814688305326114556242808317768406530921376372165176655112344515703674644654929628998002408951406733282342537662007680595157398875611863123818204848000612638721946473783879282279872350784108208448610199495269080055395623476920041663832629407423083830805964904378969296393716237912761422994122913637861400369979572382459874692234617000142218958627927558525786105026175817316328863692812395733897766561872876925744064922093865450092424426824814423512534447297824428351790810272019882244037722520625959925560148782904788162887615115067060577720856969377331278414918441429023746806761740288627181063912664546251678365037951798116992360458619453441)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece226_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece226_q852_oai
