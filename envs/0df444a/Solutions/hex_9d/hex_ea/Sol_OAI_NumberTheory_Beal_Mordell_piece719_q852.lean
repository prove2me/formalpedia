-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece719_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:50:23.622003+00:00
-- url     : https://prove2.me/submissions/832a3696-5682-4cef-b1e4-dd9f52ce1019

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
private theorem piece719_q852_oai : Chunk 45165914928 45209357252 :=
  certify 0x103bc2db6a8a0822316248109c8b229242ed3518c5017d72404cfe5aad69618003fc7aed04f690ff1c501cafe913186cfc539a18040f196ac13719852c10171356cb58b53ecd721805b052696f066ca4fb84cd00328d1832c4c5565482062d5ee53013b2a84bf036018e6a6c281f137a07b7583f1dd7e71dd7647009cf9a1453040f75d81c3adc3efdd42fcadc100f3ca7b07a704e4782a521c6d8125c6cf771af13cdbe8001b7ffff800207ffffa4d53bb57f086341b372680170acb76b8378fdd9cd2c0c0e9825d703b36607c8e010b5391750ef2e23f040180554a719420eb69860623d2526e01028ba24c702aedc6de45b9ea617a07d23bf211097e5b703591accc30f7ab3c5f81b9ba8a2ef0239ccc0d8cd0362d0891157654eadf81f4959110af361adc0a1a6a30e36145c87603a9fb36b2215cc33b040800207fffe800207fffe81a529fd4cfd7c3de819cdd00d98a9435179cb2c0ee086b49a20e2cd33ae4810fc988f40912320664c9035b37cc2d7aa6eecdf819c63942ec408094206c902454d39194148f0b582023b1f14c90f987c9fc3035dda4e4d4e7043aba1818a33264d0337937d1c500bb2fcd4e0330588a82063f0fc5853fcc4e0b040af683f379a1e11273628100040ffffd00042ffffd599765386432d23cfbb2c03e86f1b0c1fbe8f3a58e066b1e623a1fae421c1c70316555e02226c955b97920798ebce4e3b521b95ec70021690607787051d378a077bfdf6d16058f67b71402b95b5f1b72e9477e0817c72fc81490a3c02f0c0d14060642c5c78237e040010bfffec00113fffef570fbb491f35dd8a9f240ddd515b13db757143859606afa4f4f11bedcde5af240a44c563bc975da36f98e014412654c1fa3a0c8b140c92a9ba9c2c4c7ff318e07f7550af46318ec60c30067660e2d49350e49218080c0d69671c61f7a3483e08100046ffffb00048ffffb5afa938e8cf40e415eb2c0d334a529e1ef6acde86481cf8352727aa03ad40d72c0772309d322c609d5d860652041d2c64d67bc031403a4b76fc4497f4475f8e0035cb7297ecae0588b1402ce51616787e656d5e8e01be65f659aa1fe4c97c70216831647b096d3c80638180c0d9f4c7e486169bd60e2810004cffff90004effff9bb81faf96235bccb43b2c0cb6333b330ffe9ba19d960711023b776c5ad9af40d6edda22e360a370be28189b06fe0bb1b6515adb2c0b2ed2da04819cfb8178e0494d0e126ebb8a429040949beb20274fd7962de48186fa93db4f6db674b9c9032f1ec4bb931761ba51920203000ab768fcc14a175bcd65808b596c961e1608f605d2c0800297fffd7ffff7fff180002800008000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 45165914928) (instOfNatNat (nat_lit 45165914928))) (@OfNat.ofNat Nat (nat_lit 45209357252) (instOfNatNat (nat_lit 45209357252))) (@OfNat.ofNat Nat (nat_lit 95160577971087189913946807465337776598607082290948994835416740408628153580917499330484034137834736835159597864399938161390826996345358320195135472053128450146176147237470944216343672935178396913564565989342818147573407257736319205151557119872806290345930989126829871745221279986490625971508853825433584460558156662028629267254151128087314852861175079467357281265562116309239557373696705598089346829258431422210560311760753400564646657320200036126503634432033896105845184146994601973357593630619750413581839970657494240069706539235103220443391580477030359046498282723012555664164673374450817789248657225449475493398708067863574525706666137627711870780321407935227324036115508495857457589964901601505804477535749429711433961846001630132570908107237182952776312305171099923282273244171300154996535013195281048506652802368925461290009634980463493027287551977367731981537252911942857013022592548315861892397532483447479151939337727674842321013361156873010546175364603223328279822808004139707454377342111116545214776317468700752490106314981067579349472486281618838369778546693011808919736506275319237030332983386533110353720060088206272189028664069078303486597687634748937741663225938800881448724264982508649783536109571892303944650588451081697899963843948571723579098408393601676742213496930057702518199140563337970898803240054590654026989358313117820081960017930054379991098744256861745964641294719496939552217552047186399291813961622874172162297939112610079780836451906397877240338341749619844675196848848863513399365279280804453781173731876833370772153370917945969527072029743110354745163418032216484234630127548795674010612569839340205134552123972425224550644916332859101042912286746860201900173848078062045041524853220134465554947027018682845515749131250834342560406076138672535379545384241832932317630741798629823283734114850983378572304985283933256349941669439904810795039992584325502662624817407123788465850795573924236206521865477548872368441536375829075079028017543970793186474115467886724251234106588545597194085504524400740679800020416492587483831776427721020114697880433928897453486546214777050113207819018107468956329420804114263318073380317907950243022547661269192438786439269778651530926816522635223018594583443416543580088802371666839291025806814813161609527104432941230180065966622858655165745608918778275889103241227) (instOfNatNat (nat_lit 95160577971087189913946807465337776598607082290948994835416740408628153580917499330484034137834736835159597864399938161390826996345358320195135472053128450146176147237470944216343672935178396913564565989342818147573407257736319205151557119872806290345930989126829871745221279986490625971508853825433584460558156662028629267254151128087314852861175079467357281265562116309239557373696705598089346829258431422210560311760753400564646657320200036126503634432033896105845184146994601973357593630619750413581839970657494240069706539235103220443391580477030359046498282723012555664164673374450817789248657225449475493398708067863574525706666137627711870780321407935227324036115508495857457589964901601505804477535749429711433961846001630132570908107237182952776312305171099923282273244171300154996535013195281048506652802368925461290009634980463493027287551977367731981537252911942857013022592548315861892397532483447479151939337727674842321013361156873010546175364603223328279822808004139707454377342111116545214776317468700752490106314981067579349472486281618838369778546693011808919736506275319237030332983386533110353720060088206272189028664069078303486597687634748937741663225938800881448724264982508649783536109571892303944650588451081697899963843948571723579098408393601676742213496930057702518199140563337970898803240054590654026989358313117820081960017930054379991098744256861745964641294719496939552217552047186399291813961622874172162297939112610079780836451906397877240338341749619844675196848848863513399365279280804453781173731876833370772153370917945969527072029743110354745163418032216484234630127548795674010612569839340205134552123972425224550644916332859101042912286746860201900173848078062045041524853220134465554947027018682845515749131250834342560406076138672535379545384241832932317630741798629823283734114850983378572304985283933256349941669439904810795039992584325502662624817407123788465850795573924236206521865477548872368441536375829075079028017543970793186474115467886724251234106588545597194085504524400740679800020416492587483831776427721020114697880433928897453486546214777050113207819018107468956329420804114263318073380317907950243022547661269192438786439269778651530926816522635223018594583443416543580088802371666839291025806814813161609527104432941230180065966622858655165745608918778275889103241227)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece719_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece719_q852_oai
