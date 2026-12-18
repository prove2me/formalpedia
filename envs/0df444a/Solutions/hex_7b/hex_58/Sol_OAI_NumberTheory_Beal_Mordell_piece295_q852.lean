-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece295_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:29.64577+00:00
-- url     : https://prove2.me/submissions/96bd77a3-6a82-4880-9c21-146dcfadadcc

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
private theorem piece295_q852_oai : Chunk 7717651512 7717773312 :=
  certify 0xbed2562a19603f8e8b3cb03297ba20a4b668d5c7e380f5451c6b369595f8a0b2c060bce6a03618534f78600bb102ef0a3272bd2fc702e8265646fdf74ff9bd9207744a90a3d572479efd2409abc834cde0b0031ba49603e50f39c6f6207bd67a4b016b507d6de83803f67765816f52f733fc7dda9d41c901d7aeb829b921f3f404e5807b14744cc24e3e3f6b1c05c9a88af0dc08954c1e480809a6dbc594b9f953cc900c1fe9f5fe5a809db8207b10ddf57dad563aca47014bbfbb25b078b517d39204418f6ffe1eada15f040ee155a59fb0d86188d8e00268063799fe547dd31407ec818a4dda7224d386481ac6c835b2bc6d209af1c07fb239f0bd3062687e8e04ab492eefe1daebba8924028b9c22ae8d2d9b9f18e01fc9a91b1a053966fdc701920e451f786d36d28201ae20779086fd44e8d47015ce7d58632abab8cde380ef4b2b2d7579a562f51c020461d3f589c4695be281185842ac80112be1c10066259420c64468ae58a062e0c5ae9800e1fe351405e0e09c9fa8daded6228064d6cb426a64435dc4502a6f61b11dc6208d778a021f12062fbce9455a9140376b90f8b3053b566e280a6de59f2fbc0ee9bbc501db991968dcd619c108a0264fb8e2d18643403f01ae5c6021ae7b8677820436ee286bc871b4f3c30339393898f49d9b0382069be822e2bea8977143016d63ad3fd00313e7a03e6899daba4f25c23f140a24689b3ac623504d8602d1e11dcfed5df2aac300e95826531a1e802282065257533d5f5f50c304086ec0fb4372f84e918604861119f35cf15592430200514765e90931458206a0c62e2a2c3ce9b3f01b4a4bb839afec962e1816f77088581c877c041020b73b2cb64339e60820680bc89b8c80e215d97240fe9c1d114cc893127e02db45d3f7f2696d409ad9e552d0a5ee4ae08082322573e520a8dc0292a4114dbba55b77e06b6b4f1e7af91323acb24073ba97d62e9b46c7602ec08d65ee9b4bc4a9f2403795069dd1a0fae7606378f6560b1957b3b0360e452dab0ee689d813fafc7ee12baedd3d0078e0650aeb283e07a0761d637c997761d071c70346df1e0816f0a35d8052512a66b7dc4b49c649032a6a5b305403605d809e7008ffaa3cca43d02312f6a2dd26a7b77a01e723dd3a0e65adbb01a1c9bfedf1473add802c6d2429501778b79450352333f10e8c7405d81211cf2ce121ad4484f1c01b39e1449131075c81dbd7a558283df839012c9cff864faac50098f3f56d810f5d592c039865cebf4db0d1b514e8c1fa87bb7a600733b7852b4382ce3e49a8b7d8c55d6efbe627666c81b4d2875345a28738fb2e62339c0f8bd6dee1807a0153a49fa9f0ec88053c032466d8cf5692d9c7c241af8b79cb1a7304101577ecc104f7841cdb9ea77ad80c6a08cc90bf70ab8f8cea2d0ec1dde96a06d1facee7d1f14e7aeb24042e35685a9f5dcc0a946506c8076a7f3d4a8673adbd3eecf3c1f8a0f73bf78e6805e66ab1324bec5d5ba9e435c099afff3f04461b6ddb3c6568f43e8b41233b2407060120be588f75446d3c1d5e1664ae4eef5ba3696026aaf40bed48d092904036c9217f459b3c5004cb76a807a553e888108bbb3df6a313b59a01b12ac9601bbd9ae90cb8fd3dbf010410b07b1cdc2a8f2672eaa027738f5b427e92d3b7ca26f85a67176f776f960291c5db278e84d178a0de754022b7a6e6801d265dc78c5b09b3dc0f3883f2405076481d4a98771c030d26ae011d124b178c3032eadc79ea7d6d12d14f3e3806d277540efb3ce4d3c43fd502317c50f505495972371e2bd0b2f262172f1c039e5673a46e0fc5874bae8810551dfffe2930cb73d635b4e9452ee20b68e01494d7be16dba326f403eefc10af1b229c548009e0169d6c656389f32d882295e479a236c0a98a0114196647f94a8fbb013862bf640585b20bdf796981118f630d14d2bba3f4b70bce1bbbd052c909e01bf165bafbbd6d4f751404ca197cf612202dd03233a60565a6e6905498c361e5c8fe3a0f074f7c5be68197e96286ce0a972ec100f830cb46c553b6f3c019a0103cfc845c232ed746c87e59f72a84eccbe581afe9067d5cd8765d4100ce865c23dc2daf836565813966f1a98bdabb4800b38001c800038000180002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7717651512) (instOfNatNat (nat_lit 7717651512))) (@OfNat.ofNat Nat (nat_lit 7717773312) (instOfNatNat (nat_lit 7717773312))) (@OfNat.ofNat Nat (nat_lit 809793777795805160049619328899662221105766654645586596055930216815394238957095778901452244661795041082078463625298185392064675334435744170124011183542759851569270466453027315299362520553474187908618834707728837300142941815901740400381999267078583990862994499018676659819840287241403520202105780967913605877967362742881750575479044099276884048275703535064497013005991626422541995718875323574262692508364202602999525069858891666140038778362475156730028269487102909489133834518924473411147917997404328517859928527195785435740893500639490880816080172096243060620491457633785050584601883481514093353786776862121750457044738400388646432179898607648652238818281989740555881168854738889035697720053543546862007920784004466024412443071344779332554402339560443680761344374862753347073453710585091112132424472957831181030679549510755791564700478402012042142132303279144656612054529301382899062171479285169523799704996612751576631432582871694323040104503431670518213408799128009723308440676754307824488087034153390412507412228560768156083163811941829079513281147686645902341603235478624022524157726856613073548196507317734654686383483242553869804020648149438924830702015773153205535338762538999389423664108626477462471877764077008338400093750040792938630300991245172877815247264623979598843068684459192191751680665911523568080269373314268373702866814697596363847282086854129484652709355177210254961455176869143574269889720550211442924681180922509646048514844611217699179774871448275321388534602937283134292101638255809468997515626478907965659304146703475810318875796171030064543347129935493046340573264154030795524488070029800422153757422337137882400182059672173103763397289593285082479772740651763682922987145194791392775764976562091835842822606570793005510093825929727313501012175197816779666974774298508843444119428788718200502749441895148922528872005686596771378504713638608894242243532427463061270753748105462536634591049136527961266395468683964997392694288221851098750096238624289795831533990045724737952287810388588097240840358989192216740307225065738884079414273691635339446008437016889250658895342628773257815522611777473768565992320347924093234410512183137994632173128975140942134757469777896796428234220122254867961473414251208687428284779870689740615371976944329681720564198083097197102473885153706225640251621470390271825554639134620558038098940115348359038809448169644424605605861605855346285481215312165045528877653012208845915559539989683386158224383619629599779769359566852630590864226697756011403075046559629907672371726590945662890965937942360290832500643601279268318045019965742055714280440140659120965067859022596886162820377288745757461493258677210498945462765909183867550862851760465693549907713252917382736291228852086425381629000448081871797365857018471801352730314379961743046431062460342635562372989114287284363705710627643110469339699367320359041944632511406331833795557765650814881958501426300950319952518822070363601151238907021795387498631302238715444366177434627569797225671849012358322813100706457202443445453979549652427411238133553648755782270297754554690543386966275023478850104709406899076189882064504415345563756162425254429120857531824013016951232002259713585965933000123749190656539601697774123038918979940988707716034355752072665526192649973215570665255266366391351048627030001628118307160366588016787629668806230661103701888604585258034213590454071855568637321933134469889692623531086987826673006626020184731233224516977315489490358130504502546457486332164143372550316317988810270999833482412411813934769528292564760882198520124562017160437605509564660952375238198829448622570580764992566190905502339780241006040303873848945087319126781979739560685676411370340353) (instOfNatNat (nat_lit 809793777795805160049619328899662221105766654645586596055930216815394238957095778901452244661795041082078463625298185392064675334435744170124011183542759851569270466453027315299362520553474187908618834707728837300142941815901740400381999267078583990862994499018676659819840287241403520202105780967913605877967362742881750575479044099276884048275703535064497013005991626422541995718875323574262692508364202602999525069858891666140038778362475156730028269487102909489133834518924473411147917997404328517859928527195785435740893500639490880816080172096243060620491457633785050584601883481514093353786776862121750457044738400388646432179898607648652238818281989740555881168854738889035697720053543546862007920784004466024412443071344779332554402339560443680761344374862753347073453710585091112132424472957831181030679549510755791564700478402012042142132303279144656612054529301382899062171479285169523799704996612751576631432582871694323040104503431670518213408799128009723308440676754307824488087034153390412507412228560768156083163811941829079513281147686645902341603235478624022524157726856613073548196507317734654686383483242553869804020648149438924830702015773153205535338762538999389423664108626477462471877764077008338400093750040792938630300991245172877815247264623979598843068684459192191751680665911523568080269373314268373702866814697596363847282086854129484652709355177210254961455176869143574269889720550211442924681180922509646048514844611217699179774871448275321388534602937283134292101638255809468997515626478907965659304146703475810318875796171030064543347129935493046340573264154030795524488070029800422153757422337137882400182059672173103763397289593285082479772740651763682922987145194791392775764976562091835842822606570793005510093825929727313501012175197816779666974774298508843444119428788718200502749441895148922528872005686596771378504713638608894242243532427463061270753748105462536634591049136527961266395468683964997392694288221851098750096238624289795831533990045724737952287810388588097240840358989192216740307225065738884079414273691635339446008437016889250658895342628773257815522611777473768565992320347924093234410512183137994632173128975140942134757469777896796428234220122254867961473414251208687428284779870689740615371976944329681720564198083097197102473885153706225640251621470390271825554639134620558038098940115348359038809448169644424605605861605855346285481215312165045528877653012208845915559539989683386158224383619629599779769359566852630590864226697756011403075046559629907672371726590945662890965937942360290832500643601279268318045019965742055714280440140659120965067859022596886162820377288745757461493258677210498945462765909183867550862851760465693549907713252917382736291228852086425381629000448081871797365857018471801352730314379961743046431062460342635562372989114287284363705710627643110469339699367320359041944632511406331833795557765650814881958501426300950319952518822070363601151238907021795387498631302238715444366177434627569797225671849012358322813100706457202443445453979549652427411238133553648755782270297754554690543386966275023478850104709406899076189882064504415345563756162425254429120857531824013016951232002259713585965933000123749190656539601697774123038918979940988707716034355752072665526192649973215570665255266366391351048627030001628118307160366588016787629668806230661103701888604585258034213590454071855568637321933134469889692623531086987826673006626020184731233224516977315489490358130504502546457486332164143372550316317988810270999833482412411813934769528292564760882198520124562017160437605509564660952375238198829448622570580764992566190905502339780241006040303873848945087319126781979739560685676411370340353)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece295_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece295_q852_oai
