-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece735_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:50:40.874559+00:00
-- url     : https://prove2.me/submissions/ad9dac59-b81b-468f-b979-ffdcf460f291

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
private theorem piece735_q852_oai : Chunk 46130987844 46215239012 :=
  certify 0x61c3c2f66722e0d976d9203b9f6d32be8edc732c4700bbfc2e456603c8e456380f50c63289d180301494900fd232554265778ae1c9207d6a329804fe7dfeced240108393e41350a278d08e07fb57826dc2ffb2b85f240081ab6a3b115e099a08020633dfd5f12040bd3c903f4c30a2216442f7d82015a91f248f3bf7158a03340f4d40487d139b75fe0810001efffcd0002afffe202b1e10e5ff7c289f24901c2c7e05ae99e93f15638076a1e81024fc0e67b8acd00c22fe313a9f2e6c8f589a04000abfffbc000b3fffdc000bbffff3fffc3fff94001140010c00104000fc000fc000f4000ec000e185f29b6ec72d8886cf734023e39618ca5f9cd5d4b9601cad7468dc79ad06ba5f340507891cdae5a18874499600e059689b646de0740dcb0153e8a223b9d3d44c0592066475e1dca34125efcb4b00bc9317dbc52461cc97e5810004f000350005700030f68c6641ee50b2aca0d2c0dda2fcd6f421d7a991f96028301f96232746696bd5afe380c45bcb2f9f277d52cf1c0155f20354380aebcd58e01b1d302b329c27070b72401711d37e44cab6bd018e06d45449b4999bac50b1406828ec658924bc926b8e02a94450049d5b0b21b140e75e2f989ea8eac5a0810005b0002f0005d0002a6f829db6a227f39afc0b9e786f7293c0e2478601f5eb4913afd17f829c700a6f22395eb53e41d805dee82ef4633d31fbc500a2618a98eaa34efa8e380a0c026dd7963be1d3dfc8228083c00d938cbcb04bd019d285488a9e95980660f80e118301954cc50082b77b273e4e4db80764191d04e17b06374500b0144031d81f6435f8031cb4920c4596621a4500b362d1cf2cf75441f8a040017c0009c0017c0008f3acb139130b14fbb00f42af69ae299ef076f920460cec456bc6f2ed24f2403f378a67f15de898a0802ae118af86ef9b87af1c03b6201c0daa9d903d52480370b69da60de9d6830c0cc4e91f6172a4160e08067402654e4f19e1ec1034ab7f518947c3e4b8201b6af58ca80a4fffcc300bcc082d348ec787a9069a0110ae8c22f51a38dbf02000ba00042000b60003b79e137d7373bb9fe2e3802c62da0c6253ee760872c0286017cb883abe15de2805269977c6578153fc100f1c3d087e80aa1c1b49201e44aa1db0d3d03e207240c1950cad24b5271dbe280fdf8e93fead7f0bdcc500bc1f506fdc537fd88201afc8907e3d7c18bb314036188fb30d075230386014df217f21d7dc088c303ea63a1c1cff619dd8040c0683238bf3f1bd0375f3edec52a5567409a580a0c0506000d008f5fe10f55e3af2401a7a291ec6d42396f38e00eed9718164a41dbb02000b200032000ae0002bd1a450471517c265692580111e53ff9a848da14f1c08002a80027800178000780009800068000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 46130987844) (instOfNatNat (nat_lit 46130987844))) (@OfNat.ofNat Nat (nat_lit 46215239012) (instOfNatNat (nat_lit 46215239012))) (@OfNat.ofNat Nat (nat_lit 1167420188610735298463020425783117318003184530535525167770467394621791691593073016232526328010992959671400504080088336315481208460392045941862634695653951798401966800819949970627684861860636856936375853512380739110796309094642054072427199769734868589945159216743011943004851161553630510141739418900745640408666157476474513667844734263163706065768341918777281996773553961914431217689180167874169397449054624833736111146954070002089470133776396817221343298474403426437156875648684821286665284244784998139663140729495301947472969686699050375526722885922959817317019700256704798042772448210207563339011115644368801421214589037110893849177997382452708361736331746388584780630468366255125441363899676003381948320062347558726017124486366247688159668306035068355686079700530633968968034016263925145766779014812175857690960829044831152887140550728163824680680183650491704154741932138118638837482543067030837465945543187140279488001605137919319465015547428671201797936818549267607666842645409601708869090856536175222095965901848483759882510129600880136937906490038407863753377382414727333799701277998008812388201146666426700488790527121476354167470270791227662955019992404401763119218161709015637207622782433712444157614678942537291087746910304572901699374287086568675878752146012279699728608771359083891658012277992429941155502099352649013405710316540635497619771997507860394717333855178890055879909960348694420487874467705100802527017026426461482636564452702719041980829672350010109686145352111282006263362938363149491167231424137549130853360861587887517045456955330668540308911096205231418936714731692096783984215751751227085912906012521566025814155811692845255567799983107187175133294401696803845076345668480766342446715734064838023464637368371199214057831103099574823627281550128582644000628269113200272059102484866108961214008411668922646030638481497357862840290672220189296709072079963096315651328134565452036364479653327335009914067898967697006942546096680934286490755137399789214636493706351833612948183204062400495033426773234193601827828373301821878401907775650904045928903400149143291257809428275952294199271873682098637781871798679247410202524833213186744821916806948109786714985242463251677943506988947303996065379591553831115489205091830725987498569581892952523653315990093535982557876155099869187125650321246324233105318669145343310143414250404411830809695467853740564519456740035346385716467174757013799905518944267) (instOfNatNat (nat_lit 1167420188610735298463020425783117318003184530535525167770467394621791691593073016232526328010992959671400504080088336315481208460392045941862634695653951798401966800819949970627684861860636856936375853512380739110796309094642054072427199769734868589945159216743011943004851161553630510141739418900745640408666157476474513667844734263163706065768341918777281996773553961914431217689180167874169397449054624833736111146954070002089470133776396817221343298474403426437156875648684821286665284244784998139663140729495301947472969686699050375526722885922959817317019700256704798042772448210207563339011115644368801421214589037110893849177997382452708361736331746388584780630468366255125441363899676003381948320062347558726017124486366247688159668306035068355686079700530633968968034016263925145766779014812175857690960829044831152887140550728163824680680183650491704154741932138118638837482543067030837465945543187140279488001605137919319465015547428671201797936818549267607666842645409601708869090856536175222095965901848483759882510129600880136937906490038407863753377382414727333799701277998008812388201146666426700488790527121476354167470270791227662955019992404401763119218161709015637207622782433712444157614678942537291087746910304572901699374287086568675878752146012279699728608771359083891658012277992429941155502099352649013405710316540635497619771997507860394717333855178890055879909960348694420487874467705100802527017026426461482636564452702719041980829672350010109686145352111282006263362938363149491167231424137549130853360861587887517045456955330668540308911096205231418936714731692096783984215751751227085912906012521566025814155811692845255567799983107187175133294401696803845076345668480766342446715734064838023464637368371199214057831103099574823627281550128582644000628269113200272059102484866108961214008411668922646030638481497357862840290672220189296709072079963096315651328134565452036364479653327335009914067898967697006942546096680934286490755137399789214636493706351833612948183204062400495033426773234193601827828373301821878401907775650904045928903400149143291257809428275952294199271873682098637781871798679247410202524833213186744821916806948109786714985242463251677943506988947303996065379591553831115489205091830725987498569581892952523653315990093535982557876155099869187125650321246324233105318669145343310143414250404411830809695467853740564519456740035346385716467174757013799905518944267)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece735_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece735_q852_oai
