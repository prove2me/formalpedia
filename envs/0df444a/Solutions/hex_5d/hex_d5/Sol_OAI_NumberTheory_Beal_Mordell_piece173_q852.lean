-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece173_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:46.942469+00:00
-- url     : https://prove2.me/submissions/012aa3b1-ce74-41e8-93be-18da9907ed7b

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
private theorem piece173_q852_oai : Chunk 3817692048 3817953288 :=
  certify 0xa52793d65ddd4b503bc70183705cbd7fe5a3e7a024e01ac616f42b24c532dd301e581663cb32976e1979b4394d2de22070c0362645f540df4f290f9c53eb6046bc0002974dfcc2f3f925c16d06dfb8c0eab7e680f32a28f63279fcb3d010fc1d9e6ac9a584a39cd892d81b760235c1a3ac0b8f90e070ba4f94d6b6e4619a2037e5c86c53584c358b9e20f22c2dcb9a58601010c0ef1637f372b34ed2164093fe231569f5215c7d300b5a6b6525ece5bf72c05c90b5e0c8277d1aa0808b6314598cf24f3487979b5c0df05b50426e8736dd954616d72fad57158d1cb031af1cd0dffb599c88a7a025d96327cacc701b482dd47b804eb1df803c832c5c0e87db6354c90021f4c64615d5743c832c5c0e87db6354c902a2c67aa93d556866a3ec7c596c38d5be2cd00558edcc35d718db807eb9b5825992100f512d7f5c03e5fff1631455d6969db0362a0328d428cb03bd53416dea6fdc72009c0fefd92e1d79a4f1f3407847bbf2cb0129a6ca53519d6c94862e3d7c901667c62239b50d4586180168f1552a94df81860a248d901d78b4a19609c979d7a41ac5c1a6d8e7f370c501f689a78be074196841ac5c1a6d8e7f370c501dad360374169791e59e1fcc0901c463cf00f881bad5f4ae87030e3807252edbf8aa83424fc010718db04eb82a5ac52492a81e690a3586c3d2b4eccbc37475161629e1539678172fbf3030436bb334c5e0298c12ed8119e480d789b75a2a4b4d0abee5b3945151dad920115ca48253783896dc30011811df25dbd8623586a6980f22784f52bff834e08e446ceb8db4d8e4e181799d2e693572cc7cd58b8765ba7b3e98749a053fd9b1e1614f0f492b24043cf4fdbf4149469a0806d86159570c02803c4533c07136e2df8c95fc9c7a6d86159570c02803c4533c0a8eca1e81500b65a98c96a11999b89bff2b2401018856976355718cd43e0eb36c2ac0ac7015f035221415b1fc6a62c1dd9bc6f4063f8d4c583bb378de80307458f7edd32c58171c0f58cf976470f5d91581f7b97ad499d10c47037476479675515d6a30b746dc21a4c552334098b75f0edd44cfc91e8e029196782d36c0aec3f00cd991ff929f9e54e37258baba0665bc4ce6d6fcbce3e1daadca5f194ddfafeac55ae040c594af7355ec3a02fab61ac58c0970b9e96076e3c7366392ac4b2a9dd61e83fde14039200f7e5209d6a6a82008c812f835f877a021b5e6b51e908eb99a40e3e7f996e96580b43daa7fe3e2f2edcc503af9dd2cc3b3ed9dd803020542b03ccbcb073fe3d5016e6a9adb0c4c569e8b952ac66f666c6d52ca15300ab3b56cf957861a8c7f5c475d327dd1fe3134094352763afc5579ae98ab7b122e0a0bac7019b57d81f64949b4e6e97c16323f92b39dd8d7402d31b596512e291de7f42f1d9f67a13584202fc129bbb712466803923d9ced0003daf4349008bee0e041d90f779fbef9ded8010d0e1b4723cc8dbe2af2a70aacd0e248c80bc8ae04c9600a73066b392d775e22f01b72afc7f66803dbc5505bda8b8bd4cad786b51cd87a031628a3062927800427ffff2c1272e72650e85e6628127390e357fb295b570c0468d23cc38caf13f4a8e050fb50706cf19431cd470090577532ef494c0341920404cf5d871a7ab7f40b53408db7339cdeffb7e254e9601e355af5a959668df4303dbbd5b7eaba8db42b63811f6364165499daa4cbf2c078d0340c1c9f09a4b0a4810ab074c23c3d5bcdf4d2c023c4abcff0ebceb7e8603267eb003d148afee3c701dfde7f5ec46238d228a02ad22e2873ba522bd0408f973d239a4cabb8d78e01ba2f6d9bcbf50ece4301c5540aef1f45c2d28204e3903243a7464a5ed14080182800cf8000580002800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3817692048) (instOfNatNat (nat_lit 3817692048))) (@OfNat.ofNat Nat (nat_lit 3817953288) (instOfNatNat (nat_lit 3817953288))) (@OfNat.ofNat Nat (nat_lit 78055597490260808950754440573687557437342002871293966498689525311885168509524594887433883906290413945570574240716355462294437075397577384026222139150006484229662362207381655011234524870337631692905385868377078269161168730529851906796162540726277144603200626037727035245019507733876796406105183224949371236002995569675668728376140392402364256983321816207797822141892111943900825388318185726559906483944058459852370326213756769572535048136206532947306111158402810356606831347258586500923285588087517506039595192946243727572970683555250507321816833378551330562175854045312500760695274101031443813859344344442791487314604211551462992259567874851610026528614875718246933569099486028382713752252099416872594605427402482367298457753696875398807150719307059052482932218226024482440900560448885989543380749539313797161189537803174500898205403141733367588283255479739703548231319263149266558164414599315787655507567500141256065336756804878014815542786797884682797321422006269014089179112726014526933466587488506177517093025940190860799936350793894602232755671517828159974303846923655480682726017676423474528154915908209506208711252911559069929711772228995433848276574963175189312606886690693837689895754155019771647662701562111107986003407232985467390683815391437007506017133139191562730095639888965708537522268491306885303683047877805891624191369773179324087297696144098181150531217978434902086434375386568060966897921230763700455924344852979002974061523111402290860966315813670914329445037462992400391723667416179757829011401384655166827989405866378932909040305899870490027081650808566631242645705124523159123880854732974335739005925243314606830351318162276179434346962150683998377745427816667330479728079755736417644419606216051166367664711265100684775304785234471832631332274387096287941099868996536366435508326115960423211549986859859311337321860588473783397339727286310949869339179942090414259372026916011504156817691304248500497381996121096469593540055377916537463833888338866174545922907747273635811425295659230417398819993350230803238068859367681924630364530966576030257643146674960216127702873629691812510622597071792974843942374624511562244567036252120663114824537962124688817850527145956234919043188699487571421220025108198171451758948930198792009735346713203236202216886883931699886894182242679105843601022969948407304763440189632959198342369199465467852870823667060217580715578473899032203292633291067828415847190548778850111302081708433244155506132107238970674145050448756720590109619783382616298064478983947385528773811880841675898634261673082673619939969792007513323967152509651749862283227578610704282648350466222032323702623003878141025040145392748097298059333674359812608739697289492159490672556478614461451502857100218608448998099500059377406172408114844488562251983431925414673299251176077646182506450354950711333353686735581817271659236532253503725514615413202168349763919881852473168601416215964932038698504981030107183123404499735055368290142887909346152067603096632318651253237901976645321469723434931556372522196204775819377115850950473913989802345455206114143898849504421994217546299297814239598167475486320009773162133533594470321681388297708446484160216872812813735748269646836874494557365086751841146822978756896358400) (instOfNatNat (nat_lit 78055597490260808950754440573687557437342002871293966498689525311885168509524594887433883906290413945570574240716355462294437075397577384026222139150006484229662362207381655011234524870337631692905385868377078269161168730529851906796162540726277144603200626037727035245019507733876796406105183224949371236002995569675668728376140392402364256983321816207797822141892111943900825388318185726559906483944058459852370326213756769572535048136206532947306111158402810356606831347258586500923285588087517506039595192946243727572970683555250507321816833378551330562175854045312500760695274101031443813859344344442791487314604211551462992259567874851610026528614875718246933569099486028382713752252099416872594605427402482367298457753696875398807150719307059052482932218226024482440900560448885989543380749539313797161189537803174500898205403141733367588283255479739703548231319263149266558164414599315787655507567500141256065336756804878014815542786797884682797321422006269014089179112726014526933466587488506177517093025940190860799936350793894602232755671517828159974303846923655480682726017676423474528154915908209506208711252911559069929711772228995433848276574963175189312606886690693837689895754155019771647662701562111107986003407232985467390683815391437007506017133139191562730095639888965708537522268491306885303683047877805891624191369773179324087297696144098181150531217978434902086434375386568060966897921230763700455924344852979002974061523111402290860966315813670914329445037462992400391723667416179757829011401384655166827989405866378932909040305899870490027081650808566631242645705124523159123880854732974335739005925243314606830351318162276179434346962150683998377745427816667330479728079755736417644419606216051166367664711265100684775304785234471832631332274387096287941099868996536366435508326115960423211549986859859311337321860588473783397339727286310949869339179942090414259372026916011504156817691304248500497381996121096469593540055377916537463833888338866174545922907747273635811425295659230417398819993350230803238068859367681924630364530966576030257643146674960216127702873629691812510622597071792974843942374624511562244567036252120663114824537962124688817850527145956234919043188699487571421220025108198171451758948930198792009735346713203236202216886883931699886894182242679105843601022969948407304763440189632959198342369199465467852870823667060217580715578473899032203292633291067828415847190548778850111302081708433244155506132107238970674145050448756720590109619783382616298064478983947385528773811880841675898634261673082673619939969792007513323967152509651749862283227578610704282648350466222032323702623003878141025040145392748097298059333674359812608739697289492159490672556478614461451502857100218608448998099500059377406172408114844488562251983431925414673299251176077646182506450354950711333353686735581817271659236532253503725514615413202168349763919881852473168601416215964932038698504981030107183123404499735055368290142887909346152067603096632318651253237901976645321469723434931556372522196204775819377115850950473913989802345455206114143898849504421994217546299297814239598167475486320009773162133533594470321681388297708446484160216872812813735748269646836874494557365086751841146822978756896358400)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece173_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece173_q852_oai
