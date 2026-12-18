-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece558_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:49.708397+00:00
-- url     : https://prove2.me/submissions/14b92d42-3065-4e94-bdbf-5747dcab0115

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
private theorem piece558_q852_oai : Chunk 26626054276 26640818792 :=
  certify 0x1d007077458c9013418604001140004e123de73137bb1fbea44b0396b162b013e7c44878e580412a7de00862e00efc04c53bdef46919990f6e9600fa0c8c12afdb93fc04700f496dd6da76467b63892069c0cbced8ae623d6b4701c9475b3db83e6e6f2180a0c0b24df2caf608cbb20860502c210bd2f354d2ac300a3d7322a7df7c52082048c1511bf36ae54a3f018ebaeb2b8e2a29cdf80683de0708775794610c031a5c2b0424e005018603be816766bc693ce90408003a80009d08596e1eb4db61669d9600eb706de355bddb43f9cb0107537265762ac020c1920189848e5ba3236529047006cdddbca8a7a959788a00f7105473091ce2074300559d394b6e736687a00eeff5cf4b2c3961104093197b4a12ce2b1e07d96022978fc0d8b99f423f02000ee0002053d57ec87080c82fb89201e5190e2756b1c86c11407e3a241c9cadd248ab24806fb213fe936d7618fc033c9b891ecd9e50662281000790000ed192be40cc2554471272c03438f4c56c85474a64396021d3c74358f3ffd937140f7288c892095c2c798602f8f5baf93dea387fc3004a9623584af75025f80232d817deb58abe674c9039ab4a2b18964b4b7a0217dd4b628fb89ae40318c8cee4289fefdd18e04001e400031a4b7cdee1686a55a6c1340dd111893aba47a7bef2480486ed078fa103e635849028b21866a29c3f2d96e381c6184e9bb54506dc41037fdc14d98ac4c57a48a07063c752eb07db20443003381b22e4e1c1aad820605e28fa4c173503b02883782c6a92dae21f8019123a60bc16916ec0262003097a58181c8047cae3e594e9f339543cd038d63b18237df2363e18018633d4b46cea77c24bef5500486d2447876ed69f1e2ffa4fa3b40dff8b0cb0078a75ccdb88ece081ce9aaa0131adbbfee4e64d3b8003c80005ab20da899f306cb11b24807f679001193b8ed4258cd003783fda3deac77d7ca38041d0d1b0d2a5b8eb9ab1d4c02e8dd5e18b33c6dc7b0007900009a27c7fcdbb0dc9a965d2c027ef8329ef49845afe89601178835c99dfae98fbf240ef2fadc41b340372948e05a6d2874c0ddf082bf03aaf8bcf2e51f5e6b5092004ecb56870c5c3300171cdf56ab5d9db8027bc20e5d6cbdefee4500032d828ff49da143e1804e1998e91c1eb40ec053cf680afebd4729e08063b5e6a97616ff986a7cd0036c4fb77a5fc54eeb89203c452ba50193812bb02a5c5515afa15211d818463b177ab6a955010c007adbf45c10c0edd8237b8ec802e1c2f39a03e99cebf5060283004eba3a988526c96978e5807670916a1d83ebabc7bcefd9007f2cfc3e07f59e1be0a6cb7e95092b24300d2ae06a3b19ea3cdbfcc4aa0652008704917e8d3a8003b8000b8000d8000480003800018000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26626054276) (instOfNatNat (nat_lit 26626054276))) (@OfNat.ofNat Nat (nat_lit 26640818792) (instOfNatNat (nat_lit 26640818792))) (@OfNat.ofNat Nat (nat_lit 1230351096600567313392646513647767281205820170865276334711435970218020936700946599341786623188932397369110917661420440708918196233888104900371767594623287955757241461416871618689906669321176309366828377736571362654330387618739354109886392296515348545158527969281625858742538980661173725635669542110133413185742337888121301694057397776283638224397671858622632144575920106789863674296469989971252839238407970700713131293095956598262645629916282303454943353075544795360760394846862972148349737424422338205275581028742169231276870665659136542638056650763010272075386152496191993600361134043976911689216171377950867497586769261509906675268539952284988334159372798966365780513732217045450602874680541842105106898670766167067812071846044427233679815225886407208359681304187541822762435971266764484169727694992373439071403521069015292499879286594481503389513982191245194078909992280392795125211212481024569428877039499353971139027837319256057106135079449285159471751280790945524350649818083979294623253920739513236945081560366566007086969497966906997450071874411654806863083727014672970643938105215872134714520508398226939014583875005318299200782739357115328724630916285998210692099655422818171206698106764539824805331140670269793618770038666145592865603661995868646234452869371779220262852167475341229322517837327601899377298554702061645273034735689274792382392823948595604018577896622171432853034425985611508854658389222998958715211172292061944581634004395620257883914557323507401461874040780547438841152366256955987562167956053887054840494190701064179624474507379275828872501961324669128506197635646629071969750634277189508452654144089350659938001434647077859030964144816853024139796352732472997508294351495397675124320127736499456536614751349885771253764231621524147966878180950419879936433926486034040072793481794603756651654733927606770303282562576535624952684011317429237994932657237135316120776195919357750812791672411812602393231285250695262271689004378222185628999406731965878416208810647827127466065510302940060678246518624135289404929211470694980391254322563746155686961485275941092624180936806537949316892411262025133535907527192998651269093557354775131770024736589225815846205129165033801742516870071985064855764088977878413860100306240028253138618452960410866343544383455029242765207700291631473897013570334708238417614151553528724939441024389514181478844528180985918662878088829716996349422641610758) (instOfNatNat (nat_lit 1230351096600567313392646513647767281205820170865276334711435970218020936700946599341786623188932397369110917661420440708918196233888104900371767594623287955757241461416871618689906669321176309366828377736571362654330387618739354109886392296515348545158527969281625858742538980661173725635669542110133413185742337888121301694057397776283638224397671858622632144575920106789863674296469989971252839238407970700713131293095956598262645629916282303454943353075544795360760394846862972148349737424422338205275581028742169231276870665659136542638056650763010272075386152496191993600361134043976911689216171377950867497586769261509906675268539952284988334159372798966365780513732217045450602874680541842105106898670766167067812071846044427233679815225886407208359681304187541822762435971266764484169727694992373439071403521069015292499879286594481503389513982191245194078909992280392795125211212481024569428877039499353971139027837319256057106135079449285159471751280790945524350649818083979294623253920739513236945081560366566007086969497966906997450071874411654806863083727014672970643938105215872134714520508398226939014583875005318299200782739357115328724630916285998210692099655422818171206698106764539824805331140670269793618770038666145592865603661995868646234452869371779220262852167475341229322517837327601899377298554702061645273034735689274792382392823948595604018577896622171432853034425985611508854658389222998958715211172292061944581634004395620257883914557323507401461874040780547438841152366256955987562167956053887054840494190701064179624474507379275828872501961324669128506197635646629071969750634277189508452654144089350659938001434647077859030964144816853024139796352732472997508294351495397675124320127736499456536614751349885771253764231621524147966878180950419879936433926486034040072793481794603756651654733927606770303282562576535624952684011317429237994932657237135316120776195919357750812791672411812602393231285250695262271689004378222185628999406731965878416208810647827127466065510302940060678246518624135289404929211470694980391254322563746155686961485275941092624180936806537949316892411262025133535907527192998651269093557354775131770024736589225815846205129165033801742516870071985064855764088977878413860100306240028253138618452960410866343544383455029242765207700291631473897013570334708238417614151553528724939441024389514181478844528180985918662878088829716996349422641610758)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece558_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece558_q852_oai
