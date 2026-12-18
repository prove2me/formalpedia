-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece344_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:07.044696+00:00
-- url     : https://prove2.me/submissions/2ec29056-f0d7-4249-bb6e-808b77c15d9d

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
private theorem piece344_q852_oai : Chunk 11473667232 11475542844 :=
  certify 0xf451fa4166d14e3b53c70031f4c61da23b8c85f813ef4d924f3297cee70c03e83bde4d0a9d881f7989faf4e5450e47c5005d2b78a6d631d687b8a0289fa6d69b94c7acbb14077cf4c8b5851d44fc78e049556975ecde0335f04029fa87f49e5f69297e038110ae35812d76b471409ae90fc27a00d90cb86009a295f9e6e19446f403f7e3af5ba88037fa0819afcefdba4b79baec089e8717f4e35016e07acfaf517f65adeef403823f9d782666c9de8149446b6da4f893503029f42ae440a77499e3803c1a13cf808bb37bd03afe18f4fe5df77f418a029507b67265c2eee40c2e48c371ec4c7bb412481a05de862ece8ac4bd00a5a4e878849ce34a86381a15d9acb2b67025dbf1c07cb6d35df262b16e2e2806db90d9f579d16dc034b1a27d518f415c81973628e412df6dc3d0130cfb5cb0e28d4bb8204b8d34cf1f9cdbb700412a9c836344a74df2380d8df8a1ea918aa8ec0df6be2b26047040a66280788712b8944748b9027249700af71a94bd38a0777066d89638c18a731400a247e7d4d066d3678601f21f2b72e250cbac19fdd3032ca18ea299972771e8ee81dc7d854d6c98575f356402f775deffb7e719c7c40cb9e87c0cb7065efaf6d50161bd9830fb157f9b49c9a7aaefaf20d0c000b8c29a4866858bb6c7e6a81b2ebffe8f48caedbd9f2b0cd60c1a3877600e75f14905b4872442638ef6408abaf0fd9327a35c7f000d5000133df0aa44d39b378aef1c030220ceb8d628a349a7960469714a7529c143ae2b240e8b766bca1261421e9648196fb0ac6296afec5351c04369d071b94f8844368e004a91e857f5c10e87c301093fc350c0aca9b778a01b1bb01092f8a55e9f14072ed841070328f9aea280f497e40bb315e490c100d770f4e671ac0956ea380dcaa846a72eac0d09eb1e2784c8e2449396000974ed2b4a45217bf018431ff0c556301d7a066acf370d4b586dc43140e0137b127b254817601579bccd5ff6767af408174ac57ff258380be8e003466ae20d2c36abb0061d4dea745b0462557666aa02427494338e0cfae3dcaffeb2090c6793d7e01ccb2533a1e6f924dce50d30186ff73210732edb78e5830fd74ca3e6dafdc9030b817f448d084757a01b062955de5f8d6708b4b02f4a86feb353961ead14df1c5a86ce0c4183340d024cdc1291d2edf6081905ac134cd1452567552c03554f60ec2cab4c9e8063ecda037046ab7c0fdd6d5020f29eaf0e332e69d400434000415fb2fbc3ef4fc9fdc30120e355807d7c4d3a9ea5812102d31e5e87568219b2c02569e6718594cd0e176480e4bc1fb42e13cea4378cd02821fe4347a6deb11872581f8e8c352c49cfeb9038bf3761e502518eefe380e7838bbfedd3bcf2ec502bc36c82af7135e430b9201301a4552b1ebc1f3c301954b0375e008342b0638018cf1fd040412ac530c0d5936f8b79692ba1786068321958877296aa704010d7dac2434eb77de806c8690f592e18adc067f807c1c6fc0372e0812a54cdb5cd4c202830c0db3b1220ca71e545a8603e20ce81ed096361304090c83460e218d789c86061a09bdfe2afbbd72c3018180ff6539d6fbd83d53d0288f7d262256d5db80d6d5d1aceed06c410bc903d15d882f7ca4ddb80631d3d3ea8d9725e8cf2c012a4a3c3337c07ade80692e365d28ce73f573b2c0820f03cda91e31997e0105a4eeabbae45d16ab240800868002d8000b8000780002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11473667232) (instOfNatNat (nat_lit 11473667232))) (@OfNat.ofNat Nat (nat_lit 11475542844) (instOfNatNat (nat_lit 11475542844))) (@OfNat.ofNat Nat (nat_lit 240323649320998759945144890004422677675855838353165817709170602629045240585951337016511390585491791702495569135522965409984530389062677510790839058206612563927823110309769491116345015909644025310756123286070808598486330837017746319531094195413362995680830908749850663383402991226067015447723903451104150233312413472541715061792445365337813908790739254712378790896676376534759225218202503730961380100231755520547613245598823997186509779930927617125133063319512139953606301956546165337570378549978182180778650497508676023873504954306043987350780946764578446897189188319099201370176885279568514779201183663135373862335846859016311194596071655344036913199698748067063685700338867697831018076187706942742018709069483962799306962110179593648608438939938631911456552786251603006765756282140245154085379442605182194507974603242943333787371960686137569800877034610986938160001865043878594020144634113767926627192249783127352133961880315540152744130415753268365608045443015699462334219112877165983612291590789074177665840918941332470783914579162943078552564053676663822647344767679575066898078599080738237212926675899492606949248895012914910860505092043192828148322898898620852225275486981450330503183546550501661364152450606495651442081944416979888386825058539209816879055834069394981838210968213390217800760245569425694301847120281475226194002410281986281971571151459590078055282740547980729830312910632543158225738471090658204613677387671816598993844504153379528768304149219130176938435145132842450015166268607027906937072045546167420279951761036480518861172389787872223506604275262938243004726033257157948579440627332905181682136066926733659697787626366684363800938958740562424882236163662300162150878585953943299408680970563216656989006222222353621050335184396482006642116176958129867846725276243059470082285287889356540405695755226158516793778125110109906362668675549867466813734069888069751710136131737402760676451278909959190448378727280596116201508710795992654842926175204758162027428840744450882252848618913930259322927683327866953234842911056255108289196563873980041680749168938805985578038541435835638110974737876009489840680234858116536510357127801134666256596327192513644615630481514168809553715253203227056157713990807301611152048684657279949597217197052412583392866202543771605900127669021512160326254937506740943190470223847804048551177199013577489940445066945242352008534308585191091495198756603549323444841755926514699492519278171160898876769381217564881354970835137111169217541885834025312370548478698063320541381121481397546727046829620440633275602759958814863889887773767499486624477333033004097166851332579893570933111046242280714408976687264588861030409258297754059310406850813249218604444826861654725783644666731180180561596036552683056261813373757187780603589503878419889578133640730828277279722609924623821297662334533351112699876397246778671590211790601604288378602154212323069735202680910310107252533584976232478941555744315547236364456146111750048436107132534786) (instOfNatNat (nat_lit 240323649320998759945144890004422677675855838353165817709170602629045240585951337016511390585491791702495569135522965409984530389062677510790839058206612563927823110309769491116345015909644025310756123286070808598486330837017746319531094195413362995680830908749850663383402991226067015447723903451104150233312413472541715061792445365337813908790739254712378790896676376534759225218202503730961380100231755520547613245598823997186509779930927617125133063319512139953606301956546165337570378549978182180778650497508676023873504954306043987350780946764578446897189188319099201370176885279568514779201183663135373862335846859016311194596071655344036913199698748067063685700338867697831018076187706942742018709069483962799306962110179593648608438939938631911456552786251603006765756282140245154085379442605182194507974603242943333787371960686137569800877034610986938160001865043878594020144634113767926627192249783127352133961880315540152744130415753268365608045443015699462334219112877165983612291590789074177665840918941332470783914579162943078552564053676663822647344767679575066898078599080738237212926675899492606949248895012914910860505092043192828148322898898620852225275486981450330503183546550501661364152450606495651442081944416979888386825058539209816879055834069394981838210968213390217800760245569425694301847120281475226194002410281986281971571151459590078055282740547980729830312910632543158225738471090658204613677387671816598993844504153379528768304149219130176938435145132842450015166268607027906937072045546167420279951761036480518861172389787872223506604275262938243004726033257157948579440627332905181682136066926733659697787626366684363800938958740562424882236163662300162150878585953943299408680970563216656989006222222353621050335184396482006642116176958129867846725276243059470082285287889356540405695755226158516793778125110109906362668675549867466813734069888069751710136131737402760676451278909959190448378727280596116201508710795992654842926175204758162027428840744450882252848618913930259322927683327866953234842911056255108289196563873980041680749168938805985578038541435835638110974737876009489840680234858116536510357127801134666256596327192513644615630481514168809553715253203227056157713990807301611152048684657279949597217197052412583392866202543771605900127669021512160326254937506740943190470223847804048551177199013577489940445066945242352008534308585191091495198756603549323444841755926514699492519278171160898876769381217564881354970835137111169217541885834025312370548478698063320541381121481397546727046829620440633275602759958814863889887773767499486624477333033004097166851332579893570933111046242280714408976687264588861030409258297754059310406850813249218604444826861654725783644666731180180561596036552683056261813373757187780603589503878419889578133640730828277279722609924623821297662334533351112699876397246778671590211790601604288378602154212323069735202680910310107252533584976232478941555744315547236364456146111750048436107132534786)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece344_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece344_q852_oai
