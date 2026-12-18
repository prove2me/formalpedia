-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece270_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:31.64986+00:00
-- url     : https://prove2.me/submissions/d88089f3-54f0-4a18-8fab-9f218b2a8bb0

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
private theorem piece270_q852_oai : Chunk 7696125936 7698318416 :=
  certify 0x36d9aaf5414e4a63b31f2c08006e8005e8010d80070e840a98fcb031c392859601c7ef1b61c8d60f3f0bcb03519e7d3aebfba77e3ee581330be183ba409998885cd02b9b61d8a6c6bd5b5f8185b1f255db9eace9371c0146048ea63cca78b9b8e039f28ff9b43d622abdc702b91cf56b280be36da46581190b908af1c4186bd02b3b67c55d195352a3b9204ca6e8242d09d3f2aa7cb027430ae44576f3618759200078adf3815f468d70401fd0c71307387bace0809c281d228f27dd3bd0321f5d1b77847685c78a04ddf4f497a2c2ca33cf240be0e26db6fd2a6496f8e054018cc162123316bf0304e5717ac8d19b466180653c8e9523289d62fc09d53ee25095380e5e8179e83c3b6a601b4db5c9029276a6f7a8721bf7a060f7665eb2c42b01595b340c821705eaba03d318cd96064974f9377689421bf02ef23e21768199617a050df51c347db6c67bf01720198aaedd905b80a262a5ab42607b503c181e0c0d051c06b6f3d0386378e0643af2c368708cf9bf031f38c0d77444b657a05d503548b698599239c7340a4f0b8336e8a0a6d003b9e053368bc2bc34c7b23040b7e40d8ea3b1c9f31860548e9c95241da0b702b31067074d8578e578a04fe30d155a6cbc2e6c30197edf305ccd83c8182043ae88ec6be611caa7140e41eb5953f1edd6e02002c2eaf09dd26ef409f9e4aacb44b2b45d5e4817afebc4cbc343f512c50259b2e36d49ec30e658a047d91397bd5306b4f040e3ec1fd9ea966450938e05f5bd430abbaf3cf0b1409db910c379fca7f260816b42667869124fcd39c903762e6efe6d4037d8e1815775190174440556bef2c0c0e23684628a37e56f8e02d6a10353aa804ff99724089499ef995202281116481dd4f5154afabdcb4eec900bc76c1f049daa2fb9192046c5df3e75f3b667c3c7032f8fd781cce98953d39205b0aef7537db9c8fabc7027ab1fe8c5be3af872d920687e1c1668f60acf50406948a5add6aa64872764817bfd869852ef46e28b1c098b2c7956a39af11bcd9600583d0750bc089ea453240be809ceeed4110c6577e681abc5ed12561ae04ce2b2c0bd75f4e1b5d7aab529466810022b001010023d00120f19c6ae0c432b9c6d0c08542c4864eca284d5de4817757d19812b3986d0dccd01baefcdc6fc1cee0691e58117b595841acb9241ddccd02ffc34bcb9a6f0cda8b258144885f8f6a47a6a16450308bee6621dc15e1e80a581c4e3f84fb890bd75bf1c0893f78da468e027c2e89604d329c099d169950af0cb01afc0bb3171b37dfdd3920564af044df00f80caba4b02e684073c17e1f692d59204bd40afffb011eda4eb240cb34bd8378570ade88604a1182748e871e88383240801268010a7ffe37ffdd80002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7696125936) (instOfNatNat (nat_lit 7696125936))) (@OfNat.ofNat Nat (nat_lit 7698318416) (instOfNatNat (nat_lit 7698318416))) (@OfNat.ofNat Nat (nat_lit 35506197323384231539553339702724302966171745825818898108310399777712866390425845820531193863249776641327198792545147068614378586953308580702419722519109259146904202306848991838223867682362450213529767076974689439197270473477126210408787473654441221929021854374734902632723860042984083699612819906675090923196351945584748024878207150006601696862035268548647296917469563681475810415643369724112098732463223007233236023209204563049875054909427250874133027619181098518887687746574396911825928525353299527619584719833154467436796673218965896568639042904541152952438864533226939536130683797600506222903718433982014506109961065130304044802158108027941511741655649415866492984274009023517457492876249207674889024838508689932244693225899116655750295673413953042627161722872403484138973203167807808866710082458610232895416773472123020261547756769932245868572950210967565460398142883650489432693405395452551891248578755304076958569973279153453135285654503547099920868665603808941792805458662928433500080404456862092371846127458774068200067924011578077668856362053519842000972051876601653468840234893681785481203301636610529263193768109000100833991135255069573015508109772475645827806598826183161310179400602688793295366330326701336886741525555715795510801109288134104229993950571040532439134125084161168993481330693801572846811307412415321067210240349851563961790442393250574861119798472561618954682681807410099898433245003101522460490238046429058170297028283670902272129386377495487667944655024906568756624082337378166611438879177523800301265443553446950103606115418197131312022446774796938462272005407319839250667691544780509332900787085724723808074081229265637622961312672825483232051860349467161066241825501874483378087513350823641792338984022739337914016465145667155427618812608179475463335021211055801923710457261323090401431532239116328646350369214086568826796076390948481307368613759378506348536332043770460767002707938310997618489105170233044050081788529748718923809349704471366342697837322549325862798990862492505168556672645749226123515020098923572981010827111275987312500791079129267485930785984437209833246652741868295051156037167931685794746385122375236053573744986993603088582548062773275446708508281614406636744516834506115676104240641415911553426330456414337070180382208438553570678128431023987579421887767774652173037289709061658030007836715682007356931083458576982700250735150168744620660883457) (instOfNatNat (nat_lit 35506197323384231539553339702724302966171745825818898108310399777712866390425845820531193863249776641327198792545147068614378586953308580702419722519109259146904202306848991838223867682362450213529767076974689439197270473477126210408787473654441221929021854374734902632723860042984083699612819906675090923196351945584748024878207150006601696862035268548647296917469563681475810415643369724112098732463223007233236023209204563049875054909427250874133027619181098518887687746574396911825928525353299527619584719833154467436796673218965896568639042904541152952438864533226939536130683797600506222903718433982014506109961065130304044802158108027941511741655649415866492984274009023517457492876249207674889024838508689932244693225899116655750295673413953042627161722872403484138973203167807808866710082458610232895416773472123020261547756769932245868572950210967565460398142883650489432693405395452551891248578755304076958569973279153453135285654503547099920868665603808941792805458662928433500080404456862092371846127458774068200067924011578077668856362053519842000972051876601653468840234893681785481203301636610529263193768109000100833991135255069573015508109772475645827806598826183161310179400602688793295366330326701336886741525555715795510801109288134104229993950571040532439134125084161168993481330693801572846811307412415321067210240349851563961790442393250574861119798472561618954682681807410099898433245003101522460490238046429058170297028283670902272129386377495487667944655024906568756624082337378166611438879177523800301265443553446950103606115418197131312022446774796938462272005407319839250667691544780509332900787085724723808074081229265637622961312672825483232051860349467161066241825501874483378087513350823641792338984022739337914016465145667155427618812608179475463335021211055801923710457261323090401431532239116328646350369214086568826796076390948481307368613759378506348536332043770460767002707938310997618489105170233044050081788529748718923809349704471366342697837322549325862798990862492505168556672645749226123515020098923572981010827111275987312500791079129267485930785984437209833246652741868295051156037167931685794746385122375236053573744986993603088582548062773275446708508281614406636744516834506115676104240641415911553426330456414337070180382208438553570678128431023987579421887767774652173037289709061658030007836715682007356931083458576982700250735150168744620660883457)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece270_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece270_q852_oai
