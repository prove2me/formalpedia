-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece264_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:22.561952+00:00
-- url     : https://prove2.me/submissions/37f052d3-daf2-44ec-8d1f-251c9303d5f5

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
private theorem piece264_q852_oai : Chunk 7674364656 7680459340 :=
  certify 0xf4c4d27eca8c40a6f4080241802228026980232be03e86eabb1699950b26813bdb1379b1512835771c0d796f6c8e59dcca6066481392c2637230d188a0f4cd025c97d0b645312c05ffd9a04d9c0383c3c54a78a30cb02c0899ecdbe6c4b9414e5813ca7945b2d60cbf5ff32c0bb4408cebfeede3a0d8e04f1620e7f66fa8dc687240ab422d68fb69732bba2817d6d310bbc4ec6df731c0a875e7e4ef916417ef2481646a8a22dedf245e83b2c098f50859e1d3c492e081a56d2dc89dd516bd3e49023c5a44a26ab7979d3ee58141dc29c3d79cb1d7f51cd027bacd5c842cc3ba8f51678146531693a76e76ced0713c08027880242802878025222e79cfe9090b8a2dd64810340263857df7a4d3eb2c096fc69ea5a6a1f8beb396054c04f45def1cf1f05f73409d23b4362aa968a2c3d96075b21c9dae7b1a1afb1409735309eba711d60ac39604f49086c945f14fe82c7029a759fc2bb80541061814ab4ac47523f5ecff0c09bfccc8a152c4217346481799569505dae100cab1c09a6efb9a284c44c94d8e04d62e832a8cd221cab140b5db6c1f96977b337e052d5cda9fdad36f8d99cb02a690b88a6c2fe36798a04e4dea645657311d4c302610880f6e0677306e180b77dc0cd6b6d7cf92bc902e0a0570956f8ad2a4cfd7fdcb0200a5a0098a00a96009ca8aa6197f33a3b491079200349336c748f0b02fc302819de7815dc94f408c89a04015a4014140161c0149cc4f9f985833dbef1c302c14b2be15ff95dad499204bd447710d16b451a99cb02b3683b8cd86a05e7279204fa865b0bacd67de0ba3340004d8cb09a34e77c98604e33a1714a4b48a9bf02acc16a25ae76df661165814283c2a0b580e242ac502d742ebc5b3d486b7fe38187bcc9733fd9319b70c091767db768c04b07778e04e1a6fc14d2b9ce09a3cb02e0a04e3d9a31ba9c02a43a33340ae03aa9af585a007b5f66813770cdcbf5989dba0572c0941962f1b61f934bd0e4814c7227ccfd44239b2e7f3c0802d3802a3802e2802b4a4110560e958cc00edb6681363904a9853b18430e673c0c78ad3adba12b7957a281451d76396f6f6a356614d025358d38bdcb18b472db9a04dcc162052abac417a033409dccf0293a3382dde58e05394edf531b29c6e301cb02f337cd80f900aeaec63814ac96d4d3b15bfa353c902e0a05deae8d9d755bce4a2b240802f2802ce7ffc57ffb980002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7674364656) (instOfNatNat (nat_lit 7674364656))) (@OfNat.ofNat Nat (nat_lit 7680459340) (instOfNatNat (nat_lit 7680459340))) (@OfNat.ofNat Nat (nat_lit 66595620221994982689526297270759519417131128859868673291413440534351131325557900003220571686286956791285686550498388058480639985443918152190279002110695731821155814648955388572817241267554122366452770117292433972550373903701394159067703603360146421039931188399810530168616281400983034919508469279794230589109644769628089350599097465508081503563651957873041361784659684100318090707656861529667368447050607462924160784190834235676664490309153579088045197499659196006060751121041084614986589511726143827937691310554259301826052326843155665330025866057905851237019864334916045140786332978476603103005390912303929905622139111100178164215544613428150560778040620190840443811647719359341098246484995676086124677620305003312751359992908848616900538465678252467205432773209912938503322120766424154301912596487499058026171744656187114857354642921948122133039327040664561393416589823152685312044412298862931914225034003501403751848540360261208403565772428497599406661238687093963706536543367030070277797703380692704586258379195829639680730097391495907265646060756753933155612343378677491909735300635612248232993609585398920749830273652496520221397539505041416037001127720326718758924183346472401465388643632961979897681840287502078657707458552448922237100912550908523489619866934186719292528768108349218426138503848875193181533146146232927807503242685163146420733899858418413898222856106415404212014941436976128211359697499542054721360451020865527716566774336182567900629976825182468793592998559878648904299220062132067276378245914655418007350774786550833901641102251117716664301512109381014213940952736595464201160100758390612067344551878226862414019424102849596229022128726758554481078124181725110835221089459613769572520835310834336436443846317981734537067403360001157591374458171144480293673365260080506951616905366819147992151998720240004615442455404807762000927021476950745119386909648501392651549985499963398416825361023518123567639688391355522471290793038179003536014515068299780098159270906795839396718687229736022193572640521417433069834857076642321143165161891856152971001866683168112163938042050212366166400326696961) (instOfNatNat (nat_lit 66595620221994982689526297270759519417131128859868673291413440534351131325557900003220571686286956791285686550498388058480639985443918152190279002110695731821155814648955388572817241267554122366452770117292433972550373903701394159067703603360146421039931188399810530168616281400983034919508469279794230589109644769628089350599097465508081503563651957873041361784659684100318090707656861529667368447050607462924160784190834235676664490309153579088045197499659196006060751121041084614986589511726143827937691310554259301826052326843155665330025866057905851237019864334916045140786332978476603103005390912303929905622139111100178164215544613428150560778040620190840443811647719359341098246484995676086124677620305003312751359992908848616900538465678252467205432773209912938503322120766424154301912596487499058026171744656187114857354642921948122133039327040664561393416589823152685312044412298862931914225034003501403751848540360261208403565772428497599406661238687093963706536543367030070277797703380692704586258379195829639680730097391495907265646060756753933155612343378677491909735300635612248232993609585398920749830273652496520221397539505041416037001127720326718758924183346472401465388643632961979897681840287502078657707458552448922237100912550908523489619866934186719292528768108349218426138503848875193181533146146232927807503242685163146420733899858418413898222856106415404212014941436976128211359697499542054721360451020865527716566774336182567900629976825182468793592998559878648904299220062132067276378245914655418007350774786550833901641102251117716664301512109381014213940952736595464201160100758390612067344551878226862414019424102849596229022128726758554481078124181725110835221089459613769572520835310834336436443846317981734537067403360001157591374458171144480293673365260080506951616905366819147992151998720240004615442455404807762000927021476950745119386909648501392651549985499963398416825361023518123567639688391355522471290793038179003536014515068299780098159270906795839396718687229736022193572640521417433069834857076642321143165161891856152971001866683168112163938042050212366166400326696961)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece264_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece264_q852_oai
