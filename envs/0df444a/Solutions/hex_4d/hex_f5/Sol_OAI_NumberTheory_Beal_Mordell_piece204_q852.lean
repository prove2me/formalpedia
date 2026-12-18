-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece204_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:49.602376+00:00
-- url     : https://prove2.me/submissions/1e061575-76b3-4577-bc98-e16bf41e8473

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
private theorem piece204_q852_oai : Chunk 7538488976 7540842604 :=
  certify 0x199b210edede97cfdb0248122c95565fe0b389393e4d02c915a6b2960352673ed9a0474fa13c6fe011b5e49cb015f1da33bf765a392dc9205a88de7f77ed79c8ed09340ba8a1215c3adb9e4dd4a6813c828fd49310c1cadc413c0a050d196dfb60fac17329e0400b6400aeda0db0df3fd6ed5a115240992d2420d33f59473e28177cc97d7c9e47d1c4102ea1ca9709e196dba539204fdc425f435248672c87cf0200722005b2413a0bbaba576f20216678158a5dd1dfeeb2a368a52c0938a540bd7c7a2034b09604dcd52f1de563017e992409f00bf52baa44c0bf18e05264423041ba9961d26d3406e4dbb4f181a4d787e8e046c957a8dc744cb7e74701fdeb1f39c0d3d8fa48a03871fe9cd6a3febe6bc703a9cce308f0e2129888a06eca88a32a8cf2ed84302d6e4dbe87a1d6ac34a381e062701beb4c72b1c10273a2891b968eb19da18159efb069b999aab8dc5029cec1c6bd7bdd21a78a0514bae53c4cdfd38f409f148302dd250659a0815ac82e8de3ab8c6f4102b2497a21e90449f7a18137c58cc1b0f91847811c0abc403e37b4744adf6280c45900fba6b4c908fc09b3e43d73d2fc404816481618c1686ad7f066e33c9031d32537eb64edc0e28a064cf31c45f4f31b252470284c325b65a05431d4025811f6a3bfa2af097ebc5c9026afe92c07a70d38f7fa5811e63ab2bb217b1fa191c09befdbfe973bfba642e96075c12f032efc6b13a11240f8966097cd993e06818e010f873af7757c12e407760cc590f93facbaf248140be73d4df0b29e129453c09023ba945f5afd405c2668131127af3ce5ad9d79cb4d0200756005f14d5d28ff3cf1b44ee29205751a6c39fdb9a3c43ccb03affbe539fc7183483a381246da8491b169cb7b0c90270e8acaf7d5f87230b9202ed71d95c4d41f2bacc701d248bb9c77ca290458a04d653956c625c30b56b240ad1e28ad3710ce222a2815be15a96518a722ec099e1737959cafa6960f668816396e81f73e3ac9270c09cd880b696ce2933593da881405dd090d60ded0f10c0aa1bd8b73b59463dd628139e83c846017353b64502737cf752e959cc32063815473952e5835148690c902ada5902bfdb475a8c9658160ec74060ed5ea26a292c0ba38fa48a3b2e0fc5559603d7b8f0846771f1261f240bb9e651b9dcbdf21e9e4811548bf8f0ed5a38dc304d01af19f27f646bc9b598a046a9083bcb449be25b4ccf020078a00632be434edf74f1928bda380906be011f034d14d5c501a01cd33fcc7b291c8204e599fa8ba46a4c7177240801ef801b67ffd67ffd0800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7538488976) (instOfNatNat (nat_lit 7538488976))) (@OfNat.ofNat Nat (nat_lit 7540842604) (instOfNatNat (nat_lit 7540842604))) (@OfNat.ofNat Nat (nat_lit 364878811523285113765946594556471282617417164630696766107568811351091773318360050542687059365823971568126085636812830631414656537244640565247852978151809478041101615995155130267754068578475133727235403107484440557352854510227066140188735987192910792997318496515521404106850549593654852070004659678933349732591935035427984716534698390717180010894731508675267681842253969042207096818011867218764364680732485049117561606566588323613020415476412817399075231476544036142245091356304248980710269948118293269465215481257303167799250178056401805668549114138752332959816056447472433077619265439601334261702919764653968748036680146995930396982334329818851942711021413815963866054229130145903156635778688808616913719459950890909832989954011151898508484469215228759711777889407625306508435834455642810383496255568286721485906128688883852170462993842864313368439007431192985628885985266439435702672029386053105943373882352561280316719007597175812786401799679239324146026256052713109616256066814977608416510202475707999728648947238641807975025124645079664561442346014176761005165344112500896781793082429503834871857617087728059941051453223736761676467144907966554814160996797608586559134243416987431397298646583522483673024173779653499150789221312006979359591398041907704043975167200733128553395072656731830186357393356169229657815044649937052436129876257509136859506385180777591629686654948832603232633130432806410015980946109012845981105550851792662958109232027872600587154079129836868149846166460492023891974013553980407664944126220638152180026041863561387959587372862744305527301806059894958458121519618538183996580742461428202613599171856772077114541807318719691843438764873821906093249966462510448341840013471531636614155465015744048143023646252659512353127022035687306894248974379582889605578986364232363312310365573260076055142902596304919121625415243311219815220150942897071200856981064065780204364330850462246304198017446754196511336767210170378974497163582985484277132315746977067832217102060141363961019018985347414565474294193635466498304555677738564782323683758663343647698661943423161943421607174623613127029612543516131978322934775044432091411814394533769252821880567729142679690711793593734635116086723349952763097795444547185593623621721081630889860346757210701825) (instOfNatNat (nat_lit 364878811523285113765946594556471282617417164630696766107568811351091773318360050542687059365823971568126085636812830631414656537244640565247852978151809478041101615995155130267754068578475133727235403107484440557352854510227066140188735987192910792997318496515521404106850549593654852070004659678933349732591935035427984716534698390717180010894731508675267681842253969042207096818011867218764364680732485049117561606566588323613020415476412817399075231476544036142245091356304248980710269948118293269465215481257303167799250178056401805668549114138752332959816056447472433077619265439601334261702919764653968748036680146995930396982334329818851942711021413815963866054229130145903156635778688808616913719459950890909832989954011151898508484469215228759711777889407625306508435834455642810383496255568286721485906128688883852170462993842864313368439007431192985628885985266439435702672029386053105943373882352561280316719007597175812786401799679239324146026256052713109616256066814977608416510202475707999728648947238641807975025124645079664561442346014176761005165344112500896781793082429503834871857617087728059941051453223736761676467144907966554814160996797608586559134243416987431397298646583522483673024173779653499150789221312006979359591398041907704043975167200733128553395072656731830186357393356169229657815044649937052436129876257509136859506385180777591629686654948832603232633130432806410015980946109012845981105550851792662958109232027872600587154079129836868149846166460492023891974013553980407664944126220638152180026041863561387959587372862744305527301806059894958458121519618538183996580742461428202613599171856772077114541807318719691843438764873821906093249966462510448341840013471531636614155465015744048143023646252659512353127022035687306894248974379582889605578986364232363312310365573260076055142902596304919121625415243311219815220150942897071200856981064065780204364330850462246304198017446754196511336767210170378974497163582985484277132315746977067832217102060141363961019018985347414565474294193635466498304555677738564782323683758663343647698661943423161943421607174623613127029612543516131978322934775044432091411814394533769252821880567729142679690711793593734635116086723349952763097795444547185593623621721081630889860346757210701825)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece204_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece204_q852_oai
