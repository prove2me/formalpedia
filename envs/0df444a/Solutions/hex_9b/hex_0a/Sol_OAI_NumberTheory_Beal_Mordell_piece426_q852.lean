-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece426_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:52.258856+00:00
-- url     : https://prove2.me/submissions/76db934a-4405-477f-8b7a-cd853624079c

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
private theorem piece426_q852_oai : Chunk 15496036509 15499721748 :=
  certify 0xc290d0e32444eec727c7039390c1da391ba62538a00d78cda8704951ae35140c9f170fce73513cb7e2816acea802cf62722330c0ed69c5e639f09739608182d54316348bd15db0c0d2d20b3a0c0320d8e080e874348706a868cbc5f2c0e578fc4ca67d438415c9606c039bbe2e932c84bf03c8769ab23bbed004f8a05b140cc93d8b147bb031ae4210fa747784c609207e3d3a0bb18d855bb0342b47d41635fcb4de181b7ca35e74b24d5fb60e629f6e69df8bf6eb0a452144991b625de0dfa009d2d14c1473d303585ea905f1c8fdb7f9d41b5bf818c1fd9731c0af8c5f1388dfb77760609abb871cead950fe72401d5951d5468fcba7604672584f9bd5f15bb038099e9e543c217983ce581c2825ff17da15262fc0c1b24cb71af3df4cde0a6806a84ecfa209f7850fc0e06070300d4f23d189f93dc558207af58421aae8a5ee4056a6c173c0bf6817607af9a4c419737675b04063ea50cded501efd20808270b633fbea2def4103243fda7da8bc76722181a756be9c7d6ee64ec1024e9ff05cb81e12306180c77cfa09957fc9cefc03729e0b955a503dc818ca9aecbd662fb6db0c0d45c83af486f9c0fb8605a3d97f1d17d772bec302000e1fff8600145fff7f2703785dc1620b2d1265806621f7b97ace0483c9d2c09e323a60e4124c6adde480d10e7eb41d87ace8f849006b4e22cf158a6b11c638075a60b73066bd8c0ac501958489e0f694a25738a0699c05739322ce415dc702f19e279cfd5355b661810a81a56ba913dd903ec900965702ca3dd3f22638a0692108e0602d074adac7037cbdd1afd27769824a3815d7fe36ff5d5f1f3ed1c07ecbcc2195af15d65628125aa7317a48cf3c3fc503e4fcf2f4a82f6b90e180f497c6aedd8e4989b0c0d28d101138af40e2f8601d9b18618b6434a4f0400c72fa12b3b2d1f7606e6d87623656b705bf0084cc3df91b095981cea1db31db1b546bd034754b10d987767b9f805bd3777b0b7b7b010c503ca118f157213fed7a07f70c9aebc24b3281c4702a2f5b648712e76a015eb0e39e3ef147418c7036668d9321aa6a9c5f816b0fc406e49c80f13132c0d01152689c73cb6de81ecd34143172187e8fc0e0600834bbbc924c1af391f2407fe8d946fa6e85e97e01ee512fc5835dd02f40098ee0c4b1cb35af7e0780fb86e5e87e4cef040adab479d6364d69718600707f7e3082141b3b0401618aae9887b82d860810b3958da62ae8dfa70c040602a1bbfb6c849af0c0b140ebb7b779d80226dec860638c130c01c9c082f40872ba01d3422432a386064cbc7f1c825f4e7f314086fab42098bae99d8c8e01c5338988657b9a67c30111ef5e94cafe8d0468a01b414491309fe6fbdcc703535cea99020b2b6b9e3804d88f3971f1c6d18cc500c097758645e179f51a3807a3d49ed00dec1b81c5033cf23a0a5479790d18a06380bc1e22ef7c3507c7023968f8d4a33f79d2e1818220298783a76f13631c094c4a3cec8f57d0a278e0128ba1ed3ecd542613140800527ffdd800538001c7fff57fff080004800028000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15496036509) (instOfNatNat (nat_lit 15496036509))) (@OfNat.ofNat Nat (nat_lit 15499721748) (instOfNatNat (nat_lit 15499721748))) (@OfNat.ofNat Nat (nat_lit 17033651838223864857929380786467660520664121683122651160980174564163084168747528591619194123001387103294878440348574161223539904295423414586737511522574859014561331798277045997962013033739830319529495690386820299121637282578000530996528631433100465555557549411875064134842364522711922190279454730237073415400534010216671950518949319900703835454662717517914205464993169877113566976430820558008698684849425047435021007045498921540728596756258019149677970623914121923062701484369338066354615333792698494043552942253849936643963826146109263128766503156314042561023303183753840109008009147813509571170778092503611701666520399008480709946265229011753205336047625164279127985472204571622447457083213155784661277842166977516334911904058136357224162231107701155140429871819097158999749970524487265227592057106194670925032157946933949712418406965494928872730988582179095073916668376642438402428714504227536565653206092165620134334382235873512814236308710680565706328877024068046807272792584720105284709684092509044588338296973202052866753900640156222747411809147692227248795318089928738076446718832704198228050790913843231426938546200362412128111059958936946251691861408933999307666870495066957393096485515595587734381452187472935969238775491635260390628084693875149675026717935162560212441396426874233003099057678142484982706245228099903459819277617608957131742679247341247208521247097697372367050508938148753658374252711058506748728214810074106077678654305532102109247885105227586558273834318061001480502350581226940877137351757612560959148425319995903466565854568946093275352482767727828927278977280073559527881403504271358656327810678991491061236258344379534564147758495706545193109395661851811086447921623365256173641006759570968138166672625777121048211179436025063433891789926065903802723677330827743337267691539348560186493511177206689985430990911881560546993567345719092549721057909478356745980921596699893264823341479215269346151979407173016905587074480538667601092064318403726172015976260627162920070325807210607858871090623600230670752242141060460513116597230043732871511981475377579183769664232993877402685328677886198220025284302196197974426172858044531303781132602433934147888243427903738569071527844523898455646808393624315280252221424950109306507249547042458873788003996106970026929971949827931206652739878712307676575910914236127835629698235222055388231066402857328190835085376890660860191461735769632829826712903489737266712554803952874220797153022939753532781783563401749988179104635845967638623663962216945557495708823132755727220568608609103922705643379711340189562195268633912610190580926276866535295979787031930197602831578368691507187859324034028789004984909827) (instOfNatNat (nat_lit 17033651838223864857929380786467660520664121683122651160980174564163084168747528591619194123001387103294878440348574161223539904295423414586737511522574859014561331798277045997962013033739830319529495690386820299121637282578000530996528631433100465555557549411875064134842364522711922190279454730237073415400534010216671950518949319900703835454662717517914205464993169877113566976430820558008698684849425047435021007045498921540728596756258019149677970623914121923062701484369338066354615333792698494043552942253849936643963826146109263128766503156314042561023303183753840109008009147813509571170778092503611701666520399008480709946265229011753205336047625164279127985472204571622447457083213155784661277842166977516334911904058136357224162231107701155140429871819097158999749970524487265227592057106194670925032157946933949712418406965494928872730988582179095073916668376642438402428714504227536565653206092165620134334382235873512814236308710680565706328877024068046807272792584720105284709684092509044588338296973202052866753900640156222747411809147692227248795318089928738076446718832704198228050790913843231426938546200362412128111059958936946251691861408933999307666870495066957393096485515595587734381452187472935969238775491635260390628084693875149675026717935162560212441396426874233003099057678142484982706245228099903459819277617608957131742679247341247208521247097697372367050508938148753658374252711058506748728214810074106077678654305532102109247885105227586558273834318061001480502350581226940877137351757612560959148425319995903466565854568946093275352482767727828927278977280073559527881403504271358656327810678991491061236258344379534564147758495706545193109395661851811086447921623365256173641006759570968138166672625777121048211179436025063433891789926065903802723677330827743337267691539348560186493511177206689985430990911881560546993567345719092549721057909478356745980921596699893264823341479215269346151979407173016905587074480538667601092064318403726172015976260627162920070325807210607858871090623600230670752242141060460513116597230043732871511981475377579183769664232993877402685328677886198220025284302196197974426172858044531303781132602433934147888243427903738569071527844523898455646808393624315280252221424950109306507249547042458873788003996106970026929971949827931206652739878712307676575910914236127835629698235222055388231066402857328190835085376890660860191461735769632829826712903489737266712554803952874220797153022939753532781783563401749988179104635845967638623663962216945557495708823132755727220568608609103922705643379711340189562195268633912610190580926276866535295979787031930197602831578368691507187859324034028789004984909827)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece426_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece426_q852_oai
