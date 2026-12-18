-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece261_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:18.774096+00:00
-- url     : https://prove2.me/submissions/7379ec9c-0b37-4976-a37f-6aacd4c9ee90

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
private theorem piece261_q852_oai : Chunk 7580672908 7625400000 :=
  certify 0x300000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000ffffe78811e1ee0d06135bc72c04df4cd4d2e8c1e790ba480e9164e0e9048533c3b1c0a2370d0eb7fdb08224648074ea3fce24e2bba75c500842aaa04c10b81c941e581c8dae9281ddf061b04d2c04eeb767bc3a79284fc99601239a6d100dcd5d9d2ccb01d4c409e5fa27c6de43a5803792c7496acf08c83352c089f0312d7967b014227e681c0f91e1e4df51f1eca52c08002d7ffff79f7eaf586b86450e38960786af07c946c8117fa324036a4f63c3fb46c7398a480314d557369207a5be4501d8dfa2f23ac8558561a580e4022acf4c4b80dd7952c03b4ccda16d58feb571b96040026bffffc1aca011b7ac0542491cb01ac93df2af1a07e839a380b9b9941b894aa22b3ec901f02c3d30dc2e4f51daa9a017faf6a783c4acbcbaf4b03e98004a55832dfbf81920458f8e0c92b011e9c42334067d49bf846c64da1e76481b3b3b1d1ce5f00fe24500f1d8cecc787962515992068d76889abf3b2133fb2407729da29c5f67a9bcde481a078d85d6c56ba0342c9014b8f8dc36bcd68d9536580ff9b9c788d87de4d4bc902552b46e17edf80c17565812f4e177eddc4895e91b2c035a0d64830c625300a8e01adcb57a781c06ef224702b8146ccfe856a079966580d58782ba1c3a3ecc9449014fb56f10d90ad51be06580fb3fd3b4dc80772226b2c0869678370713b52811996028b092e46f066aa3519cb016514646a1b14619438a58044fb00ac58391d23d032292d0a8642bf8ee169206c34e84b8df0a88677140ea59c6811bfc7db46e280474ab6667ff1a2aa4f1c0a92586b2a60d486ec1196020976aa956affc4071f240800627ffff3d3e66780f3969b68e696049e4ffa1a4ceebfa70409b759e93352b3201586039695a7353e20cb2028b3400d821122ebf5f7569ba481911606d13d520800ec52c02c021c97b5009d544589602b75bc8d17a40ef60fc73404d0c30339e26904348e9604d0c357cff3dceb0704093c2f0f6830324791c5a680bb4a969f0f324461f412c0a211ecbabf6a9f60fb8e05ea6b12b1ff6462b45140651b3d170ca1b1b55b2480846485e5dda4b4383232c04bc319fe6e178ad29ec9601e84408707a793fe03f4b01f070126ebb2206acaa920187c42c4d507aeea4cfcb001e01c33d30870424fc920593f9570bf2c0250c1524080072800518006280016800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7580672908) (instOfNatNat (nat_lit 7580672908))) (@OfNat.ofNat Nat (nat_lit 7625400000) (instOfNatNat (nat_lit 7625400000))) (@OfNat.ofNat Nat (nat_lit 427562383557065174540266867978956885614910121775905482809916428743805115779326411066176826347284565624876773703063027570104129245768533175355090863118270550967821178725893975725548915110329492557767225754915239678439224588831194464896721997108341316530568126914278109201803173608904716747115652317368317720452701929543429410343970317684266551693114905243981293381885085389063662616332227759232135535789161212136198688735612000502205899502397132086218815831345715639712211856798478488844961367712123668195346510069505673472676753476674709150966029677410981139529906910961985278002237532675137825606943982709285525883302800367162401948869390574422629464441306217709761627255364161184033946336312738233461329653421184265715370235181684157586348283479101372586544845361619596701010098894496416483200415140137817179911685020838036300092808539755900190881516937386448843902736954590506687414167886312591609925231146798446596211473223525674592104873293334729994338378652504559407275473090281082658028637372907918778892187194613126394994467662484986409548390937301301873796753848293374822142494316808931448391817741180398959383081438080582781817569660280143077191385948009216655928742148731495765347912662115926238442037305924556468706054139098170074607419752943245338619795010361774186397937528799598807980958343338778876234821913687978885564051099867394114334383918597327318809530005673252850361624787147667136719198862432770006137578164729047174886278225218751449736976172084164257099418676682293698472178622828773287479258950565249585241673907257198989389153443022031299014343722041788327488770190560265745428996713545309552840133499072122914167356779504058061064800029312896914808110700888994047992014964891692706093075248624167357398593280356793269371276588733425611097763294579663090276177090499317913528908395112318291016123623050290288650385317135337023189980115228060609821972164862277435890762752415750749362687447647536058859711302097150702932384176266989531213208965586206096616644708046921359310274695350972158085770328462435113593357800829943103847288079420798454894304583533780458613907638024644362337920444204637161433586810862189609544233008480263213302955420265080288026044727659632975641322728760364133062988377476482279970077109816129898318553714702097776128457231371030842760661400678762668561802238607425676863618433683960697067400033985098927885246439164842248680023072977417758107448868119853626720918685318552488080268304469556218476432131590382949724483148482631957262567494368004948252311374082997733857465975730202204161346988161318948710209559075367001240858601008272611912869119091604566586609569281752561407129618847505171627212597128037960180846101816783636596572189179006438543300781831392261122362696137850604271630252695214998579356144773825130136560225956939126995115216882018373846233620781659336198937631225181616993006530627434434208743199635492987309199242726223138385447878657) (instOfNatNat (nat_lit 427562383557065174540266867978956885614910121775905482809916428743805115779326411066176826347284565624876773703063027570104129245768533175355090863118270550967821178725893975725548915110329492557767225754915239678439224588831194464896721997108341316530568126914278109201803173608904716747115652317368317720452701929543429410343970317684266551693114905243981293381885085389063662616332227759232135535789161212136198688735612000502205899502397132086218815831345715639712211856798478488844961367712123668195346510069505673472676753476674709150966029677410981139529906910961985278002237532675137825606943982709285525883302800367162401948869390574422629464441306217709761627255364161184033946336312738233461329653421184265715370235181684157586348283479101372586544845361619596701010098894496416483200415140137817179911685020838036300092808539755900190881516937386448843902736954590506687414167886312591609925231146798446596211473223525674592104873293334729994338378652504559407275473090281082658028637372907918778892187194613126394994467662484986409548390937301301873796753848293374822142494316808931448391817741180398959383081438080582781817569660280143077191385948009216655928742148731495765347912662115926238442037305924556468706054139098170074607419752943245338619795010361774186397937528799598807980958343338778876234821913687978885564051099867394114334383918597327318809530005673252850361624787147667136719198862432770006137578164729047174886278225218751449736976172084164257099418676682293698472178622828773287479258950565249585241673907257198989389153443022031299014343722041788327488770190560265745428996713545309552840133499072122914167356779504058061064800029312896914808110700888994047992014964891692706093075248624167357398593280356793269371276588733425611097763294579663090276177090499317913528908395112318291016123623050290288650385317135337023189980115228060609821972164862277435890762752415750749362687447647536058859711302097150702932384176266989531213208965586206096616644708046921359310274695350972158085770328462435113593357800829943103847288079420798454894304583533780458613907638024644362337920444204637161433586810862189609544233008480263213302955420265080288026044727659632975641322728760364133062988377476482279970077109816129898318553714702097776128457231371030842760661400678762668561802238607425676863618433683960697067400033985098927885246439164842248680023072977417758107448868119853626720918685318552488080268304469556218476432131590382949724483148482631957262567494368004948252311374082997733857465975730202204161346988161318948710209559075367001240858601008272611912869119091604566586609569281752561407129618847505171627212597128037960180846101816783636596572189179006438543300781831392261122362696137850604271630252695214998579356144773825130136560225956939126995115216882018373846233620781659336198937631225181616993006530627434434208743199635492987309199242726223138385447878657)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece261_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece261_q852_oai
