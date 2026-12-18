-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece729_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:50:35.589479+00:00
-- url     : https://prove2.me/submissions/d664ddda-c251-4ae2-8bff-c9884b81331a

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
private theorem piece729_q852_oai : Chunk 45773164712 45816501960 :=
  certify 0x130dcdbd4660ae8f5e805d13eb5b0003fb18f0c0ce3b06c782d778f5e81ebf84ef6212ea50130c0382eee683831f8dde80735227ad54e5d8124fc903b85ff0d452cbcd9d808291193291337efaff1c0c8a0236016d7a05c80b7492e1c2818b361dc502153b0b6615954817a016425510068da28e2b37fd30035f95117b12161e4000a40000400103ffffba8ca073dfd812a5ed12409e391e069468c14f7e280737695e5794f68f970c0e185ec7726818ec036e48185a51b6a06fdfb9ef0c0cc00030a619be7cd02648190bc2b5924c3d897531c0e6ca578955d0481de80729aebcd6774cb3730c0d982b2ea59b0da1c80e9de68b6d0655793d0072de24abc6f3f0ccf63806e8462f93d400feec0e210e4f6829b46eb7e2804e7b0f5688e440e63bac03b6c03d8298a85cf7c45de7e6592de68cfe557ea1c5020007dffffa00079ffff4e5752905556798439865815fcf767d212f962dbc500d991379c4fb87e5e6180a3b31fdf71a11fa3ff1c0c3bf42b25a99f7be3124813b34877d8f9ce044410212025f327bc83f3df818ce75b103eb8849bd00f522d85051c236a00765700f0301793db040a372fbea36f6e82df619601517bc3f039e6ce670407915f29e4f77ce873b8e01dea001c5b1b9faaf403c843a4d6c1a856dcb24818626f3ba8063b68ec0c33f92f30c0cc97d98601676b7f7c7bdcfe890403ee9e2b216b7bab88767a880d5c4f98f7682bbe8001d7fffb8001c7fffaf73e986853e5b5b7088e061455c41f49836394d4cb015254cff890f8a2e7a3920797fa7b8d9f0564951140fa473cf062022530f064819d0e9df18425c4fd631c03c20ccea426aa338638e07286ede206b26742f40dc19519cdf2a2143a081db577fd09cea51fbd00a1197a612a97aa066181d12e1b5e32eedb1f30c0319f3f6aafd649a81dadf38ea215c4514a372c00ff09d1001dca1fde8100036ffff300034ffff00f346481508901ab745017c4e479b59eaf40d25920676580d9da3e34de1164b03259ae83787387bd75d92048983edf4a8ce2e437140c9ea91b4e20f4c57d96480a2e8b82e608f6622b0c023bb22d0835b378c4e2805732da60bcb36cc08001a7fff68001a7fff5c0b5db270dd8d8d5d860621fef1bd261426345f24038d60c16b0438355ec99606d354220fe5517369040e9d36271709db5576067acc98b0916fbb0094700c6375d330cea7205f800d610e53342f939641032039712488619f6ee18100034fffe900034fffe66e12647ba061653f4ef2c0e69c7136a4ca3b424dd96050603ed93caaca68f040fd43e4878303d52ba0815874424926e48e032c5027dfbd982a1a7cdc9be3819f5a33b240897347e71c0e2cdc149c59397ea3d8e0382bba844cc68dcc0f1408001b7fff3800037fff580006800048000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 45773164712) (instOfNatNat (nat_lit 45773164712))) (@OfNat.ofNat Nat (nat_lit 45816501960) (instOfNatNat (nat_lit 45816501960))) (@OfNat.ofNat Nat (nat_lit 275061089974671524900712836340962495751544343297676035093089588173300742949482825791005867965706940098391650341272706565376076639138020502145840109535300625162396805078780461941479005331550495873661117353631562194576921787569407596481673239105174569876742843545892611079101685299062571842595607846831847681606926790210670458094748309193536464621987743592317863437139253396730256185131229464765465975158830817303140184421276136095181413796560917295450811085296935034004127555976271997813218847652157000484115368409146366355752685081354471503655002065949696970461866791040656432990505295030865906389816397672663641497857871152888906520816279972664744089525010345512426147046404087482910883553301888960368861564145661342065164647883522996468746484149925435996532634223778676187831901058258710512571098424080138937839868629700561564595633951737318817419838769300143540604414239625124758822461009549349517260059750297057859996150923763845602742687233272074685691177461807221931762496138404185629647243662591687100277639773109031065213521585673385298911152329481710351730912016705048298517995840698534321068645320421037781831020716381740933884458166619140454578744384722777627246493491615860553254245901900965834857061503858715001759993114813096349529377765293234572609827120281098927991436237777099311408536834679811553173585589780324812123476753073541137707547013592640478199504397878663080156648337496505257051476153628171067862957205821610245132219560269431150111991907906361846496911463394766739056043591821641052047010802766717836710044984982037001399192204859608131801230217841757565185642470276680462500922090880998349759644522405185527690753964975336276506095182651689945275290312638147394298470377441322138217894726619642819195803852544555065958370502676972192983976485325930384279206858266984755783522544630975644679278626652115645175876678902194083209113349251081556149657437459715323897422287796477477678673761058721902253607050673649931688729237625265823846004588787337839093718536108907069933997324611281325347390238358980226742694909291800210695318608835708611129316580639213005933271929157071806303433845054232392207347265394522063589317376017842703182585331500041188001495886387589818377414924785380021116608139054176438644956913203334135575551606323567344096287983539633956662222319461730554834710065024964930853318212315010323125408575034488703312568308015780013126586063809038114353166073221458814307453133487739535321869160284171) (instOfNatNat (nat_lit 275061089974671524900712836340962495751544343297676035093089588173300742949482825791005867965706940098391650341272706565376076639138020502145840109535300625162396805078780461941479005331550495873661117353631562194576921787569407596481673239105174569876742843545892611079101685299062571842595607846831847681606926790210670458094748309193536464621987743592317863437139253396730256185131229464765465975158830817303140184421276136095181413796560917295450811085296935034004127555976271997813218847652157000484115368409146366355752685081354471503655002065949696970461866791040656432990505295030865906389816397672663641497857871152888906520816279972664744089525010345512426147046404087482910883553301888960368861564145661342065164647883522996468746484149925435996532634223778676187831901058258710512571098424080138937839868629700561564595633951737318817419838769300143540604414239625124758822461009549349517260059750297057859996150923763845602742687233272074685691177461807221931762496138404185629647243662591687100277639773109031065213521585673385298911152329481710351730912016705048298517995840698534321068645320421037781831020716381740933884458166619140454578744384722777627246493491615860553254245901900965834857061503858715001759993114813096349529377765293234572609827120281098927991436237777099311408536834679811553173585589780324812123476753073541137707547013592640478199504397878663080156648337496505257051476153628171067862957205821610245132219560269431150111991907906361846496911463394766739056043591821641052047010802766717836710044984982037001399192204859608131801230217841757565185642470276680462500922090880998349759644522405185527690753964975336276506095182651689945275290312638147394298470377441322138217894726619642819195803852544555065958370502676972192983976485325930384279206858266984755783522544630975644679278626652115645175876678902194083209113349251081556149657437459715323897422287796477477678673761058721902253607050673649931688729237625265823846004588787337839093718536108907069933997324611281325347390238358980226742694909291800210695318608835708611129316580639213005933271929157071806303433845054232392207347265394522063589317376017842703182585331500041188001495886387589818377414924785380021116608139054176438644956913203334135575551606323567344096287983539633956662222319461730554834710065024964930853318212315010323125408575034488703312568308015780013126586063809038114353166073221458814307453133487739535321869160284171)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece729_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece729_q852_oai
