-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece537_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:59.471495+00:00
-- url     : https://prove2.me/submissions/f3116433-4486-4713-9d69-902f320c3a47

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
private theorem piece537_q852_oai : Chunk 23291388072 23302037340 :=
  certify 0xecd3469d237d9ba55f1401223ad6c9e0cc2c5e8187b2aee449247d0793dcc4b44edbf238e38504b1fad48d018cbe0eaa61147935bd50023b8b28a11b63db7c718ffced217095a070c02a6185baa02d681497b25fb57d6bc07fff67ffef800317ffec3da65ea8fde95d35e8046d663203774c7b6c5f2c0e43d965efc5bbad77aa481b96ce3bf5ac4032a7112c03f89456ceb5850fd76e4806cec4ab85f815edf934900e729fc85dd447148ae381678fd909f813b26fbb4901c70d767def342d03a638195d211a0539f5a5c8bc900c17e1dc78ae2ed7201d55ad50e82dcafe4b470358d9b0c824711e7ae1802771531ae6535c4a645020d7815c4c1ad5a4478a078d94b58964adc57d9140e95eb8ada3ab43dc81846c532b16f76909ac500cdcf6c02321fe3d6e1803efcd3455cec860cc102a3eade7c0dd5ede7a015644c7d30cd485bb1c70122e22d477ba67697a07e1ccf66e63c4e364874b014e2dbb2e7bdcf70dbf9204b3384c7b4dbe143b03e22e918a56ebd5d12fa5818cb446c4cdd2c3b90307fbcea44f374a72073b838aabae7157d3d140c51f579acb2c3e9c81a0c0d0600600ed9d302a085ad3c702f5c9ada8a7bee1dd815bd6939a37feb8c5d91c02bbe01281026c385e8078eeee109119c793c103490d93b5a80ae8dd805de343150c225c5396c90015c1cf88b47e4997a060877d3a0e7c4892e75240072a7cc05f6710fdf860689123a8e2c5314bb013adba4da11dd9200cb92063f6908682fbb4c13f03cec3b87394a7ebf7a041759f1e01b6966120bcb00adb684d65ce58c4df8187733351e95a1abc36f2c03a23cc935454f5787e03be1b3f3cdc42a2e72fcb02866272265a1c2a99f80d44ca46a5e0bb17783bcd01534e134bc5e2cef778a06694691ae09993abb02000c1fffaa000bdfff9ca0ba0d818724777916381176df4a5aa9b299a3dc902af4c0cbf5269fc12a3920534087f3a8eda89dff14037f7f98a10cb528d35e481ffa8ba2e29691b54c9c902d4b735ddbf058b47663816b1d02075bd9c849ef1c0737367dbef91fc80f58e072838cdbb57edba906c700f1a68ab529543d35f8a0636ebeaed2bc09e16c3018a541894cff48bf7a02fa81ec95c7ef41bdc3019b82620d02e2422582003d88d45864ae4493040cc71e905248296a6e0816713b9dd76477adafc0e6fb96ae749fd4c57e068510c30763942e9a4c7023587317689e6f9d7a061716f962667e592f40c06060300124e68e99d66ea4ad638171561eab3f125b7bd01faa24d34bd416200d01a37c9a3cf1704b37340cd2521798c93dc976019d0c72ad8cccf0824324022f879f0ac70c66066d032ecca9f04d430f73401afcaecb272e6af9608026a577dd1a9b5722fc0f3b9804926ca8969e08051385219d414ebabd0049382d84165142e38205b6dafca74c926ee402c0615f49c6024ae38607b9d3627ba703bb70364098842e61b6b7205e8942c69e8044c2f4008a31e38875715aef8607920ee132a50de48bf037dedb39a509eead2e1810005efffcb0005cfffc453aaee437e5120094532c08002e8002b7fffd7fff580006800048000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23291388072) (instOfNatNat (nat_lit 23291388072))) (@OfNat.ofNat Nat (nat_lit 23302037340) (instOfNatNat (nat_lit 23302037340))) (@OfNat.ofNat Nat (nat_lit 8134086519545523975126946321815232956040997871920037808671173393834568659236864031030982702831030640718115270084008131697128521385636465971669831574709317228982744182854631672511544981650914444405706862913922854200441833132279328845413313773714001735068685893125586814814681284046110479070131688305738427583634762119074289459837178087999746806269011440192880097472825851727696518239497821392848759927322316403071474781319026768782692189093350263706226598694602179142563685365251146160331758325051698951331902129000094847974968137077349103925381438015011194690330750585576689293537052561293884867643407994356588335729995235435544395472683331030345579059747429352422037626053254603115185282816619283609445178901132389323352297690775398847714682929696084803881723397660340172758201400923211272936226745681193311467415730197019881099136198175406062760638115606426193951227049231493272352119075669562829995048939782326690953385550288861042503860033845805948721711531673818313665660077610939238078177657030448388181999432231340588106679348047443612530301439228210988162651572665615279464677594241684554881793066938622722394814881455630967769209829538059857409741750184971824951721599613601657919120001123397477414620927736326131531949211716095650715086226317621173834753509090416189073022230442303053918490886228366072759180505889285777757909004220982309014081021004424685446962939335660108240549991692568333037252672370611415636941488023167551569426637336359132896196000714921008661804776875419825248467129166491242277874100933803037210067206540318056828411194712603066521882333674834287268425926477065436077969387369491462824110687018428169634606503391842108468697900462719717397713534124120204335113836582247384184925639369277797319916850228455711986475615164754592226185268848532597588979755494046858469257413164921060601126854970999276364052341430850575335079598520738835359771020725434244827647912662586926043361795539137544514716795205120422238361299931158099086195744147762811062853410676002330001291126129175778007878953655532206891197576492534824097989375669331211296681888299006723876471876192350158122381657465608221437052418695275601802123879341609798123031658090192972188165557083827060541509084924907147339129275589740843071096536048426481336372458964806713782495761009585971324864819598338567807450439318127710157064402340024619357535972342844720499441550235714455829456689067771536014621830989942778256843465621814144885114535271473000775792772130855544481716321466448663685634054231116492691259464743116468601955294804845188085625475364227753171539581873760192463887029701472162767832002495002218138853870587533808990506746438915661645411897814713720212761420298903642671520475817179023993556212551487329286762882662405) (instOfNatNat (nat_lit 8134086519545523975126946321815232956040997871920037808671173393834568659236864031030982702831030640718115270084008131697128521385636465971669831574709317228982744182854631672511544981650914444405706862913922854200441833132279328845413313773714001735068685893125586814814681284046110479070131688305738427583634762119074289459837178087999746806269011440192880097472825851727696518239497821392848759927322316403071474781319026768782692189093350263706226598694602179142563685365251146160331758325051698951331902129000094847974968137077349103925381438015011194690330750585576689293537052561293884867643407994356588335729995235435544395472683331030345579059747429352422037626053254603115185282816619283609445178901132389323352297690775398847714682929696084803881723397660340172758201400923211272936226745681193311467415730197019881099136198175406062760638115606426193951227049231493272352119075669562829995048939782326690953385550288861042503860033845805948721711531673818313665660077610939238078177657030448388181999432231340588106679348047443612530301439228210988162651572665615279464677594241684554881793066938622722394814881455630967769209829538059857409741750184971824951721599613601657919120001123397477414620927736326131531949211716095650715086226317621173834753509090416189073022230442303053918490886228366072759180505889285777757909004220982309014081021004424685446962939335660108240549991692568333037252672370611415636941488023167551569426637336359132896196000714921008661804776875419825248467129166491242277874100933803037210067206540318056828411194712603066521882333674834287268425926477065436077969387369491462824110687018428169634606503391842108468697900462719717397713534124120204335113836582247384184925639369277797319916850228455711986475615164754592226185268848532597588979755494046858469257413164921060601126854970999276364052341430850575335079598520738835359771020725434244827647912662586926043361795539137544514716795205120422238361299931158099086195744147762811062853410676002330001291126129175778007878953655532206891197576492534824097989375669331211296681888299006723876471876192350158122381657465608221437052418695275601802123879341609798123031658090192972188165557083827060541509084924907147339129275589740843071096536048426481336372458964806713782495761009585971324864819598338567807450439318127710157064402340024619357535972342844720499441550235714455829456689067771536014621830989942778256843465621814144885114535271473000775792772130855544481716321466448663685634054231116492691259464743116468601955294804845188085625475364227753171539581873760192463887029701472162767832002495002218138853870587533808990506746438915661645411897814713720212761420298903642671520475817179023993556212551487329286762882662405)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece537_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece537_q852_oai
