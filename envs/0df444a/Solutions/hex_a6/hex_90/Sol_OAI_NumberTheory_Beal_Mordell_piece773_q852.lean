-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece773_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:52:12.076803+00:00
-- url     : https://prove2.me/submissions/dbd81184-707a-4c91-88da-cd97a3c5a7b1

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
private theorem piece773_q852_oai : Chunk 52988976552 53064566756 :=
  certify 0x2369e3617ab6e51003c50059285770c8ec08f38b9201d89181d940e579e97acb03be3b75b4c340c3f257920122e5d9fe91f17dc78324080015800078001c800064ccfa2caefad628fa924802f71ae44b33caefdab1c044565efe1217fa647628029165102e2b03f6110c08001e800068001e80005506028ca7ed20d7de058d09cb00a729b6ed2c406d5e18a01dfb0906b7cf3d51f5c7001171d9a3c57c16442b920011c59c7331a463d67c7031d9a061f8ac68172072c457d84a8ecf438c301339a621b4f7feccff8a00ef919b14ef2b22bbf0338bbe7570a3ac27338a0180f0313068d5849bf035b39a54945a4f345f8158e5880697fb4eefc1020007e000120007e000102017876565806dace0920615047564183125ed7b24050601dd9472c534b2067d8c703dc2422801867d779618157bf54e6f78fd35015052dff9db26bd246665807258bf314a4d612bd00f74bd1cd2ecf625d810003f000070003f00005ff4fb268cb16ddf9771c03824ee3915c8483f6080272585f44e5b23eafc08001e800028001e80001095a84d8c1285a02ca3960468db0231f0d36a73454b03db628a98c66123f0f8a03b39aa7c73ec02068332402ccc30edc0bd588ef8e480ec969306985ffa97a7c900cfcfa046291721ac263818effdfb4f6559524745008a84cbf8a2eb565df80de3c739557ff9b0f30c0c6d2ad2806956aadd8605537c34f9e492ebef4071c9bbbdc43e67e8cfe480a0c08001d800018001c80000570013a87aab1c8aa1b9600a502c59ea3d65cad1324054bb6bbda56df02038601f0176005267016072c700e2f1fc131a9bd15838a07a4b1dcc80c233b5304031b8a6222b37cfd57e04da116b3492140f3bf00a8515dbaf9fff134618100038fffff00036fffff8f75a00af97c727be5c902d8b6d8a336b91f6a4b92014029d7fd6ea65789c3006f0d48ad187b5a858201037ea05465cf374aa12408001b7fffe8001a7fffd2af18066f444280ac026681bdc78992ab917282f4c9030efa971e20ea794fae65816c1deab6d7889d5a6f1c0c98a294da0dd11f3bd8e0596be6bea77cc2eab040c41ace2c1a32a43de80ed4ad25a6c09dc3bd026ce8f87e2b78d56c6c65802ddf1eb86cc589fbd009d88c6c802936f720146051672d9ee7af231405929397a04f56977604000d3fffec000cbfffe67f67e8e421e26ff47cb34080019800168000d7fff980004800028000f8000d (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 52988976552) (instOfNatNat (nat_lit 52988976552))) (@OfNat.ofNat Nat (nat_lit 53064566756) (instOfNatNat (nat_lit 53064566756))) (@OfNat.ofNat Nat (nat_lit 39465706866407779481254849378715741555367941926359429570504606157358374450095140519552144248920223260830833517829640848979381303626687218265712864361639519605763222953007862047557808463950070599945006004750050337704124156176755504675508598570653782176331208746053300803102584433600351633777012619028062979161054601776223809882410903572864458638099444009769564425361477398568800059489704369199463964116184395427058466673263523376241957331786505713046312430413220398690312796895702549335637371554366649398877828231082153495177589216461119647395421396832691935479427162653247205640921624870925011170711735741438472828154242605069433188230242855618011964036977603516677813327185486618589002245723169123828096120462747421178296387003921267811262836563284638865521380761717499336778297926125696767993526830326956633831254518800656149772298849595194246077935119453877045596174978678367062408463058177383584734014264751084411357189430613291336364670133016557457894588574736373316642320499880388711182684605748649649298956516060288801480269530482749338377326016732846633070976951491793645354022875201597787495969780843331610175407068372080465189650114559689434429650041348036989416848076215505999687025839918333672409294861050818382390523888028447555909954931230600043835298194002167121682172074010389765199521853109064888905717863349133443176159797460431074972898998159708006859098708745631519684699291446229603772279594589557177815517555147926810975125179749834091338869879098760316235614658928570775826927089441490462578101651585886653824310403126626454577904123499336312518972060285693358289614820248791246391362882444962009920787313285283955735335049802155264047263055560565350444870854360691803618747122318572804984323060695152092585240832847623758655088717771866364509592760291982911933083787930750938560748420361389663393653432855893680549003450324063711954944798993059481175913681240463329597275606260932954234125549967970786154059765187701413491424233199798159312571457325832954702780395648786095684118943139043359854275541204532719011040983166705732695214026115598137648746673344563980922895501946282637304750522499085) (instOfNatNat (nat_lit 39465706866407779481254849378715741555367941926359429570504606157358374450095140519552144248920223260830833517829640848979381303626687218265712864361639519605763222953007862047557808463950070599945006004750050337704124156176755504675508598570653782176331208746053300803102584433600351633777012619028062979161054601776223809882410903572864458638099444009769564425361477398568800059489704369199463964116184395427058466673263523376241957331786505713046312430413220398690312796895702549335637371554366649398877828231082153495177589216461119647395421396832691935479427162653247205640921624870925011170711735741438472828154242605069433188230242855618011964036977603516677813327185486618589002245723169123828096120462747421178296387003921267811262836563284638865521380761717499336778297926125696767993526830326956633831254518800656149772298849595194246077935119453877045596174978678367062408463058177383584734014264751084411357189430613291336364670133016557457894588574736373316642320499880388711182684605748649649298956516060288801480269530482749338377326016732846633070976951491793645354022875201597787495969780843331610175407068372080465189650114559689434429650041348036989416848076215505999687025839918333672409294861050818382390523888028447555909954931230600043835298194002167121682172074010389765199521853109064888905717863349133443176159797460431074972898998159708006859098708745631519684699291446229603772279594589557177815517555147926810975125179749834091338869879098760316235614658928570775826927089441490462578101651585886653824310403126626454577904123499336312518972060285693358289614820248791246391362882444962009920787313285283955735335049802155264047263055560565350444870854360691803618747122318572804984323060695152092585240832847623758655088717771866364509592760291982911933083787930750938560748420361389663393653432855893680549003450324063711954944798993059481175913681240463329597275606260932954234125549967970786154059765187701413491424233199798159312571457325832954702780395648786095684118943139043359854275541204532719011040983166705732695214026115598137648746673344563980922895501946282637304750522499085)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece773_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece773_q852_oai
