-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece578_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:15.257799+00:00
-- url     : https://prove2.me/submissions/0fb6eac7-c2d5-405f-b4ef-e7ec888d7bfd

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
private theorem piece578_q852_oai : Chunk 27210217352 27224853168 :=
  certify 0x93040e70acb9e3bed3224f010d7ab805c63eea2cc8a01e53cb49936ae971efd865300c1e9ddf375156b0002d0001d2182663bb91d4fe2d54900aa3a5f931b60f27547c9a00da1fd2d3af2f3c5704034820497c53605c8addf68812b5227584d8acce0010e0002e5b267a68f30967f870920650993cf2b26a2886704b01fd7d90ddf5cd447e2c9200988c1513b65c4eff547031934b181c9c866d82180992c3500d114e219931c005705fa13e75c2d012280b521df70f2a02b03dc500f802a3c686e173d188a0177ec59b83ba02f5bf0098d8332ba150547206504552a37515aa3b00fb88fbc931bb33b0fe381ae5cab696d9711eec02d1f1130c58d03f7a719362c80018454bf6151fc38f83c9494719d77e46db2d9a00fd6abac514ecf1122f693964053cc51f5c12f35a7db18f09714b0773fa6450342d1566ae1fbacc7a01f30ae8ca211f0a5771403c68fc4f338360f9e819ce780677833c983d00c3d3fb03426fb2686d2050b2027944de1612d8c3b305be4294b89a01aa8601ef88dd5f998c01fa63a89fdb00556a14875a2ba05d7e34b6e03c193cf1c2954900961241e610555b0008300012dce6254ea6f2bc7b2d32c067aedd26cfe867dc81d7e177d8f66f06ae1450343791e1fb9b02c5ce18073bc426f9b8b6b64c10183146d6ffdd559ce1a92011a7c8d1f9eece4ef401bdd097028965660190cd994bb6e221cf07d3406894febfcdd32175608073a8d82b5af662e260613c0383adb1e10bed8670007d0000c1d18ff78cb774f5a8e72c0ff3a8ff541b04cf948606b7536a145f68ead731240169fedf5387782a9730546db605141ed9bdc2b02d3f68f1ea96f2e4353a48600070026d44df42262e22795404662f7ff7c1bf51c7d0007900008d936fd021e5b6113054900477ba48ee86a29d4059203eed6b4daccb3e16e0c7030dfc415f5221c07182063e416892c0748dee68cb00bfe5b603356c017682026b83febd219d23cf409e6c394cf358a6002860286e1ebdd97e2b065f1400e240df3363f6310f92c9ea804b3de36fa4d710dbcc030a0345fa71db283996067bb57c1842c129feb140d21a01d819062b776016d8f3dc9955ef07aefcb003a9aec3b8575771000730000201cd2359415e657664500f030eddabd7762b15a6580852268a31cc288e619490045c5a47ec328b6bd88a00f895c98571aa69d0b1402b3e6c5755b9e7ed08601f9320bd65495713643006f4acc562b165897a0728cdf67b20aab793f0325c3a0d4d1d71cf1f81438dbdece525fa0ec0fad6e20797488e2dd78e07a1adb6e96c13147bf00b8ce5f264f5d589a19f6daa005ee6efd43f9832e8fcc31c38997b5c47a00b2c165bc6e8e0d402da92fa86adb93d91eee2881dcc6cba15e8ab5800377fffe80034800218000a8000180007800058000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 27210217352) (instOfNatNat (nat_lit 27210217352))) (@OfNat.ofNat Nat (nat_lit 27224853168) (instOfNatNat (nat_lit 27224853168))) (@OfNat.ofNat Nat (nat_lit 597377342022985723226394395300586922071032848921250714008841566644025570808299929553491956355137753248010812786196171233101461410973079010999795424171519939098012415769940270822289070117771832305704792570500108180640548267316504436943001862519468571459635942266043586955678011049236057313281710087207935996228116531532669608065835145046008774171168551405586865312390156551986460768802543998748501320042195051905825004653868715145849492644264827710594303052625808888672134615468093510799338258137490012213008310992386142967121005214557962384325591175779403137449486460661113065244588957360682592051753046821862100284656015403315289889027774053622415883807539527613199975264092437807620900371381261391388251841114123197583849653797396025860165988848357826297080631080975088594419245553706019716484418186462114301982960016376401286194224853910988197665594832436049346864138234698705308749338340352445924678639015699186634729086088629698350713432046751526636828099944247716234275994488391919888246182469099014488935173468263834422684373326479376264500416745363396849328088921429669365026871098720084319218323669830255863308811270027079561856488234273697536724193704294531963538513525316974117639166440502494461864423090564115544846162707017773794965996967666062333349031449496431214980903424946476617813337460232559738298419063321294794121449676002907218397652942563943114013552755737423371004288234781640009450816882104358284542558471861318396344114982708744063129504061027514923371710430429494223609757758397422622274922667329732846683450057919248185414000625878751993577361431130877581345195020053870072822248629457138926425702633209780527990649986962349688365687073608714858724591735629834850228835105717507702800282902987487634057716488879738846992930058636345747926997711587633425362003808246831004825335540937887230584411532807084648353754404877636259945703844360463468405129518564479806020473780531013159021058301374531007842562011002011793571919168412390188575209929488892084126633957783758121353452979678218735211960578204348329635173155393843425313971457654228891704310550981256243208087505851471963482615451553049810402519571601857428195435941744806751009981952829913562986443402728179270084761561982656109569244982414834786411053440452218050366362455434259829768294155260125924996030919461037688446861640958256311948460192810440136582984198057519861792040984068076852472727915892899544171902030958679172372906909442766108233987032197976137672035926022) (instOfNatNat (nat_lit 597377342022985723226394395300586922071032848921250714008841566644025570808299929553491956355137753248010812786196171233101461410973079010999795424171519939098012415769940270822289070117771832305704792570500108180640548267316504436943001862519468571459635942266043586955678011049236057313281710087207935996228116531532669608065835145046008774171168551405586865312390156551986460768802543998748501320042195051905825004653868715145849492644264827710594303052625808888672134615468093510799338258137490012213008310992386142967121005214557962384325591175779403137449486460661113065244588957360682592051753046821862100284656015403315289889027774053622415883807539527613199975264092437807620900371381261391388251841114123197583849653797396025860165988848357826297080631080975088594419245553706019716484418186462114301982960016376401286194224853910988197665594832436049346864138234698705308749338340352445924678639015699186634729086088629698350713432046751526636828099944247716234275994488391919888246182469099014488935173468263834422684373326479376264500416745363396849328088921429669365026871098720084319218323669830255863308811270027079561856488234273697536724193704294531963538513525316974117639166440502494461864423090564115544846162707017773794965996967666062333349031449496431214980903424946476617813337460232559738298419063321294794121449676002907218397652942563943114013552755737423371004288234781640009450816882104358284542558471861318396344114982708744063129504061027514923371710430429494223609757758397422622274922667329732846683450057919248185414000625878751993577361431130877581345195020053870072822248629457138926425702633209780527990649986962349688365687073608714858724591735629834850228835105717507702800282902987487634057716488879738846992930058636345747926997711587633425362003808246831004825335540937887230584411532807084648353754404877636259945703844360463468405129518564479806020473780531013159021058301374531007842562011002011793571919168412390188575209929488892084126633957783758121353452979678218735211960578204348329635173155393843425313971457654228891704310550981256243208087505851471963482615451553049810402519571601857428195435941744806751009981952829913562986443402728179270084761561982656109569244982414834786411053440452218050366362455434259829768294155260125924996030919461037688446861640958256311948460192810440136582984198057519861792040984068076852472727915892899544171902030958679172372906909442766108233987032197976137672035926022)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece578_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece578_q852_oai
