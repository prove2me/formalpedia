-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece567_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:01.183196+00:00
-- url     : https://prove2.me/submissions/e4631aa7-105f-4285-9175-3a6d5cbeab9e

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
private theorem piece567_q852_oai : Chunk 26903400000 26918251420 :=
  certify 0x18000a80002d8cb63d3565097f95b89603578b18d564e5a0e0fb240ca5d9d247060881e6d64803387ff7dfc1c85a1445014f9a322fb6231cada1813e11807e729336aec0eaca6be0344de0deb78e0792a3019c1c4a6d40ef5b150da6282c294b766800d2dcd67f57bea5f2faf7f5c021e1da3f1897bb6de357310f17c2f57acbc301f92d123deceaa71d80b9decddd852af2fb4100e438220c8a06bec7479d93ed8071d8d7d8ea458fabcf850437c569d2189845809a01b69ad595baa308003880000b2f8d04b9d6f0dbfd4a48025f5a7f58e8b310541005593faa19dba07d4b79205cab839fcdf693d924c702f01934f5e9f49cdc5a38020b7c3c2b26e5c6e1d1c00d7a17535b045829e807c867034dbf9478090c00dfb2ac9c1d1f67a2860626590dc8e5264bd3f01551ee21f5337b9448203647922bc762cacc3f01bc761a4dd8a2f127a030301c45a1de6d2f1997fdcfd825d4d20f6484a34d008894c654daf6d62a4398e0b2047731a1bff2696d3d8b30411e978799c2062800d3af5582a83f4aec03fdde2eb153a75a92c616881a2d59da31662b0d780f4fd26a48fa0402e92008ac1b6f0c26ccd3b00158c6f96fbd67f2bf67ca9807509d9a1e5ec7cdbd3acbf40209791023b8e69e00ef6049d4a732eca000ddfffff16a830aa0e7bd29d8207138f22df693e6abc354b000b499d0f3638f0918204001abfffe8642110ba2894417fa74b0183306692e9452c6a4a380e992e3300b54ee6f01c903488b99fd61ca2c967e92066318d8f8e25c4c0ec4703908f5323986e15d328a07dc6d18aefc6663bb00a8a4221f25191931a18074a3b1acef3e6ab3d004840d8c78b48b11972658182b989dc2e37c623d00b865cc8f1f305dd48200341a56e33f376d3b0085a8b219a9dec25d819fab1ee6bf3104dc0de3a13c0af6041f122281fdfbb157ab079efd50c0229d2a29b1bfac7fa4d9600a0737c1fa430823bf01af222a7cfa5dad206a3805ae3f8ef1426ebea41005e81ee835ad81b65d592075322a82fedb2ece000cdfffee71e0345ff4eaff22f89203b3b6d16aa8eddbda73240f75fb2bf6bb905c9b86076845addc415a7cf3f00c76dc6facc378d77a0400193fffc8eb14b2ac30adf06dac70286827c25961b54f5a1805b403054593e9ccf3e72c012134a01ed458b22e86040018bfffc35a650550f2503aa4d6cb011077de3726baa22df81cd61bfede9c11126571c014e884f307f61c6e02582079cae5e84b7030ba49ca1481152b5f81cdfcebc347b6f33bd00abf84324da63d6b1f8055fc21926d31eb58fc08002f7fff6800047fffb80005800038000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26903400000) (instOfNatNat (nat_lit 26903400000))) (@OfNat.ofNat Nat (nat_lit 26918251420) (instOfNatNat (nat_lit 26918251420))) (@OfNat.ofNat Nat (nat_lit 433531906667932169882601486781583370400813437212009005088085614544334425046710509927227548698406677310458844575828747118499293515180200606378716956718907210796797649183391224768491245166217627079132036337438507153815489299589449750410674371443483293910773203617658172183984284231592737960948747758277269460209861206166984101669101948712531236871204691245129464586798722514182826801080200285367094152280533993361507190510856127378683112559258348414423718269362624991694137336462417792306967198767054565257770177772586773626909983248906755237359265154626012306314293052567053651459609923911306476157645540829622445067143760165402420469761135423501809110271664792482177090826930123802110949199708161596398631586699606999622562113799147443189844946483027907170807029955881551707738031266982658431497246956910529964909286941462051018857458143972279940261328591194318445608327209330774498695838741088212835470825840550014628773247762134010190118527207398283957437812703141443730746943401679578647618465710410276160734626493603197158907719619884271544144707720213350188165687275780594857147893557656886503127601207211523553649222403368018786891115761482626100536695333579779973944706484889290737134658936333006570599881997702487674471245614033776118683006955721383637501464146076106007967934669747107697650179486766772767454596292543415800645347556648893028189997269332049615326072273722257346505569276766644501209172685239203647945716450515764703750602045429745491669247161406321954127225070967460284775766433359020818042620201108689776018412802903679142080151150544176883358720156448961603665590713249309725783278643191787351717173888846105914542592034162170058754826110027903657523251513579483275268018895788851434631018097952391512860120973662972979448641220424012797014063320976902970777964520560419461404238209082852936476562549047177817703259963985427162995028961699879163852690502120798080478583071636146027032600569133877149263891517242085411239014371337029265369026193287424473656728036466907854749222598556727545175029848613751566899053138822358086414669752558982725066339453193575357720430914233357739707983663393460094238172825341839431363261648969838694865160877378303340097813490379203119827706063789645573983814706517565272079024985511907850935189514930428841682586236252474630192180494342) (instOfNatNat (nat_lit 433531906667932169882601486781583370400813437212009005088085614544334425046710509927227548698406677310458844575828747118499293515180200606378716956718907210796797649183391224768491245166217627079132036337438507153815489299589449750410674371443483293910773203617658172183984284231592737960948747758277269460209861206166984101669101948712531236871204691245129464586798722514182826801080200285367094152280533993361507190510856127378683112559258348414423718269362624991694137336462417792306967198767054565257770177772586773626909983248906755237359265154626012306314293052567053651459609923911306476157645540829622445067143760165402420469761135423501809110271664792482177090826930123802110949199708161596398631586699606999622562113799147443189844946483027907170807029955881551707738031266982658431497246956910529964909286941462051018857458143972279940261328591194318445608327209330774498695838741088212835470825840550014628773247762134010190118527207398283957437812703141443730746943401679578647618465710410276160734626493603197158907719619884271544144707720213350188165687275780594857147893557656886503127601207211523553649222403368018786891115761482626100536695333579779973944706484889290737134658936333006570599881997702487674471245614033776118683006955721383637501464146076106007967934669747107697650179486766772767454596292543415800645347556648893028189997269332049615326072273722257346505569276766644501209172685239203647945716450515764703750602045429745491669247161406321954127225070967460284775766433359020818042620201108689776018412802903679142080151150544176883358720156448961603665590713249309725783278643191787351717173888846105914542592034162170058754826110027903657523251513579483275268018895788851434631018097952391512860120973662972979448641220424012797014063320976902970777964520560419461404238209082852936476562549047177817703259963985427162995028961699879163852690502120798080478583071636146027032600569133877149263891517242085411239014371337029265369026193287424473656728036466907854749222598556727545175029848613751566899053138822358086414669752558982725066339453193575357720430914233357739707983663393460094238172825341839431363261648969838694865160877378303340097813490379203119827706063789645573983814706517565272079024985511907850935189514930428841682586236252474630192180494342)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece567_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece567_q852_oai
