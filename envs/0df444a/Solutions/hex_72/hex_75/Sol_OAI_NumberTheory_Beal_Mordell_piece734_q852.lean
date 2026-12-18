-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece734_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:50:39.905695+00:00
-- url     : https://prove2.me/submissions/a3d69f40-dbff-49a0-978b-30adcfdf9286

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
private theorem piece734_q852_oai : Chunk 46094837880 46130987844 :=
  certify 0x20394c929148c01c670c041f360dc5856f29fe0804cfd1343b58f7942fc0d59e84a0876212d06628036ba63c1784a4964771c048a8fd9a34b412db6a280211c2e7e068b8300fc0b3c64f6f5262e269e080529653648ba6bc6ec0237311fea00045d26080a3e16ae9c21b8b8afc013f982d050cf0e57601e7211a31695e5bb754cb003ec924349ec370b361806dcaa23e453d3140f5c9007e2a00369c53d69f86f78533f798775979140386e88b088b1ad37601dd5d848ad511fd4feea31b640386e88b088b1ad375e4001440004c001440003ccaf9ef8f94e638ac17cb0034cc523744e2d02fed9202407e95a893a98635c0cb018c867f70f8bcfe83fe38029cd240b1afc957ffc501719724c466bab7f7a009d8c88acd2bbbbc2314073e58c125efdb34b6081b665561b8a4d30b87c501ab06009251cb713f98a01978bb1bc0fb79433f140be68bb79125a21fde80115cda89f1a0211d51fcd00d7b5c0901439f735f8095e00e7bec7aec64fc00394706f010066c1e807fe74d19c6b1544b9bc90078bd9f4d8690bb5d80e418a9bf0f8346cec037103ba2c7ad77ee99f1115b604d52bb7d908b5536fa0009a00016000960000e9766f132cef6e4a892e581a7b7b41e4e4f896ed0c9030ab23c7880cd9ba361920219d1eb05290ca6ed9b24054f907675b4db150c98e009bcd61e6676558009c701286d1e13b1b27614e181c3f830502062f7bcb0c0e41ae28922c632376019f9bb85e9da97e3943027aad2bb3e1fdedb80142f89587cabb126c103532e03409d31955d80fef1a34d0d4019b903a8da29e8e1905b5c18920162e8ffe8743cecc2c3003a081a93256801a3e819a019a572535c6fddae3eda385ceaa02f7bcdd62810004700005000430000100b3bd0f25459cca4f32c01dad1a3122b7d5a918607eb3f4c616dbdc7530401a872b5344bb5188818e03de1df35dc352fcd78c7031aea083992a30572067259177596ce2495040e4d44af194fc80776011261495678d46d7d040355a02c98b275565e8039b84818c7c8c716fc0f7b4e8a11a0572014d648065991eaa8064905c2b1c039a7ca0f371e22d58d7f7a6071e2a0e496f7e3b6fc9ed83a3610f85e8cce3810003effffd0003cffff9d063fdc56034ff2f6f32c0aef32566a187ff27d8605eb03a6b1ec18c9c955240e688b55b1b06e38032a480436da6a2624166d2891c014e7501e154bcea8e080b09d9897af524558cc500e4abac41000b3fbce63814664f8f338306ebbd00ca10e552e96ceb720627a693c16cfa01ef40d655e978a8c1b403b019606846b64086b80a25bf0035f340b0c28aa3390ae58126061792f923a18bd006a5c4022ae97b1ee89a759b20145779f8b79cce2e3f8001c7fffb8001b7fff94bcae368481c74e1318e07dfb6a95a1d95adb0ac7000cb3652184846ae57392061163b34880f29c45a8cb00bfeace22455274574238143c48255b6662cc0d587c4fb70c2a556ca28058f029db23437e79ad1c091bb11bbb759d3ade812fc18910e26f1b85c1031fbf81cb138fcddd80af4b1ae55715ee9cf432c0c1b9e465abd976ba608060599a38a4736aaefc08001a7fff7800097fffd80008800068000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 46094837880) (instOfNatNat (nat_lit 46094837880))) (@OfNat.ofNat Nat (nat_lit 46130987844) (instOfNatNat (nat_lit 46130987844))) (@OfNat.ofNat Nat (nat_lit 434207148205757250231082062161297767675855836251870148761405734762355126777305110388731430120354520681555952740175367295423973760388569730296113597852878883538309503961128080076442902956338853184658419424845843801330891423948223561710504245186678192298899175594688744960672602797948336851011440997937778167756111766421055370418690064414195422204125621500886662426153067130199490394569370545833544258487474158047066218788406417247810014539274337416930947326380391797245904650137329636639754197898143771414024150274520135921296250572745696240691770189253596349751526333294314645579722638614739106780040774455967036319959625599872345871856552879647368183229577571042432737614953010412074567662611396172155425912614291026619816034357506577057142490737207416031715049145956763525400155536860382975540386601421863588863291459796747221580717281066889585902429549194369325059040735644553551539677144827527946633322227833433930907577343501015785192392118083358303690701694367828281806465044114466588534812699632254962958266160479105366658943918845657460445644678118716042035983253744826036725566971926926530605408250562346266070245784693578738892007837636967778523638719300851630453150834806557394124156674475171397245697498558314853665190674550469850085109611961656893642409633516206128539228057121652665675096066735847360193053948427107745749877301009366170721224612973653548212886526379364982552194072808198932501345777524446102104314645003459461133330393534132431594487473596912225828224735890099432002049401824812328059518888780588462803832300613055105221006822361733582850817384505336070026536728862430141737180778189186408613977199434447539179398425323888092128179565428763814695163465621417913330322115199532281225161232955496611447663666232962285769392657721758758054743262255168714661686000255425764725689778761760640031367259891917860480974079104425429884380024185231078319322656815304199908895076060821207953562396327611670029749726615071638819003717960159089965589639506572710229919536859470856575953011695673241867404820243732360997546389664165546102285246016698706937454462032818720675413378004881589180308407790768260374598874220396105280174345068013599089698060948312797833257004906764909521760142460505575668437936754035964881002698426534934915146970916973113046070385621069595681459971227718578893320001079370710520461551992146137686192710851333784032086416789177323558372839593188173528252211409223693025864582084128183658572157410122173436160605546993759247602888781902546574516622944981197744954462575158881643363586470120144900178743944857317476871215199693971708690426874386874670128216288125476146946388695630700669005793404558904727197988449437239435623509023024026994331912724887538408015518146236697739318459867634342184879719426716461492337584391702465719497110585355) (instOfNatNat (nat_lit 434207148205757250231082062161297767675855836251870148761405734762355126777305110388731430120354520681555952740175367295423973760388569730296113597852878883538309503961128080076442902956338853184658419424845843801330891423948223561710504245186678192298899175594688744960672602797948336851011440997937778167756111766421055370418690064414195422204125621500886662426153067130199490394569370545833544258487474158047066218788406417247810014539274337416930947326380391797245904650137329636639754197898143771414024150274520135921296250572745696240691770189253596349751526333294314645579722638614739106780040774455967036319959625599872345871856552879647368183229577571042432737614953010412074567662611396172155425912614291026619816034357506577057142490737207416031715049145956763525400155536860382975540386601421863588863291459796747221580717281066889585902429549194369325059040735644553551539677144827527946633322227833433930907577343501015785192392118083358303690701694367828281806465044114466588534812699632254962958266160479105366658943918845657460445644678118716042035983253744826036725566971926926530605408250562346266070245784693578738892007837636967778523638719300851630453150834806557394124156674475171397245697498558314853665190674550469850085109611961656893642409633516206128539228057121652665675096066735847360193053948427107745749877301009366170721224612973653548212886526379364982552194072808198932501345777524446102104314645003459461133330393534132431594487473596912225828224735890099432002049401824812328059518888780588462803832300613055105221006822361733582850817384505336070026536728862430141737180778189186408613977199434447539179398425323888092128179565428763814695163465621417913330322115199532281225161232955496611447663666232962285769392657721758758054743262255168714661686000255425764725689778761760640031367259891917860480974079104425429884380024185231078319322656815304199908895076060821207953562396327611670029749726615071638819003717960159089965589639506572710229919536859470856575953011695673241867404820243732360997546389664165546102285246016698706937454462032818720675413378004881589180308407790768260374598874220396105280174345068013599089698060948312797833257004906764909521760142460505575668437936754035964881002698426534934915146970916973113046070385621069595681459971227718578893320001079370710520461551992146137686192710851333784032086416789177323558372839593188173528252211409223693025864582084128183658572157410122173436160605546993759247602888781902546574516622944981197744954462575158881643363586470120144900178743944857317476871215199693971708690426874386874670128216288125476146946388695630700669005793404558904727197988449437239435623509023024026994331912724887538408015518146236697739318459867634342184879719426716461492337584391702465719497110585355)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece734_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece734_q852_oai
