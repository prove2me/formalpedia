-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece281_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:45.230154+00:00
-- url     : https://prove2.me/submissions/275a206b-08cd-4c11-8dfe-99c65bed65ea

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
private theorem piece281_q852_oai : Chunk 7708043608 7708661393 :=
  certify 0x600119fffada2336918ded0c9564e25818ec210f44fca560e9a32c0dd16e024ac1872941509603b1d6097c1b8835145853401a876c96e9406a06ee2480553c011bf0620af4744902857653c011e4fc8e7b9206ab8655681f5e1d5edc70290cb3bf5c66d14a321814a429880cce50de8fef2c0cb8bfdff7631d42bbc89605c6fdbee536c691d0aa4b009eb20ddac0b01f787d9205ae4503863d08d140ef24021add58d12577f7a858e06ecd287bdeea832fa05240b130761af29e28cf08606edd1448babb3975bdc702c3a3fb19bb4b746261812705c03cc63a04c9a9b2c088fa548e2e5e054775196017fe55f0c053f49ab47240a0007e5506125ddfc5596048b235733e53a3301ecf7dc4de82865f22a658105c5ff4ff05e7d4a791c04a3149ce9d95232eeb8e0701be1ab14fff43252c7024648066ef9debb983f9201ff02154ad0d492155c70206ecbfadb261bf19369203aa78da60e5966b3f35240d88022f3f27cf4e75628110fd3ac3c05ddfac410144a105f7669b776f1e3806e979112bc91dd15f0c01ebb82959618672996280efca009332b830035d1c0e2fd5a94fa4e88e5962806ec2eae2ccba1c94fc5019133c7474e62456ad8a04de21b08ad6306b8cf470203ea656fdc72357b820729fa0d55e3d7b46571407fd68453c20520daa08178e95141bd8f1b219c50032b76d61065167b421807c422b928054a21390c09b6b3018789aa804d628143eaea4b66bc213e645029f5b4c3ac4b0b7ffd8a018dfdba524c6370b4c301b756c6f92a2fef0f82051558917baa0b26af4028b2aff476bf007ee08198b209ceb662027d70c0b1ce514f6c6f0e48f8606417ad65c93494bc3f02e12ad46deb9d3db80da96e7098c063758c102512407d7fbda5f0a820605d5e45bb4ea580b0406d74ff6530e0f7d1b2280c77d71c627ed9d164c502977edf4f6f75aba7a068969e8603b6cd478525340bdd44aabaf8b4264e1066819c2fcded099f9a4bd00a031cc72b3edc5739a25812abec9e3fb4640aefc09b5048f9c9ec8bb57e03eb6a2c9644728dbb02811365c511285c17a064a8cab5f358a3745c30334d12a8ac58091cc3f92055e2e729a7902f04f40333dc81e48cde6fd6324815222733a5da6682a4b1c0d0f7dacdf6ed3d85e819be332c15292160bd02ee49198ea2176d87a07098ee13ea4e5f83b02d0540f2b36bc445d80402f33d96b078b6f70c0e50667cb84f4b0fcce281b8d8dd847c898bb900bfd71d1348c4231982058fefaa3bb6f45e11f1405ed8b3728aa6375e5a8f29ec8070c12ac0917abbe77d4aa9e7d35425f28607b84c5bfa5f4b403b0404d4de530a109609602d3accdc1fee06c611f6135401cccaf65ecf0ada7b60177473ab0cf349f8ed3c05f69dab93f30a4580c903a606395aabdb52dc6d3e0a5b46943368056a1c8e032ab1ce1f9e7c04a3798144087a644f3f90b987f5472be0307130830c0f2c0f00bb8fab975af977e075a617686285ebb04ab24098a7b5b5c032c173a080d2c723c3864340a9b4b4b4c0d62a91535fa705a73efcce2a93ab1f119c100fb990481f4220617a059356bea98d91330ef140c74ad70f35a5dedde80cad6c911079db8bfbf89d1039713e5c56411996f758b3be6512a2231af1c05ce9f88f3db3fb6ade809a6057c5cc3bdfe6aa5baff67bead903bc1ce295aa58118456bbdc4472e0e50c05dbfbd513cab8dbcfc8e01640023cb4ceb35c61bebaf03af81b2c6766801cd71b87252fb70efc0b8271fa448981efb99f79f5fe8bbcab99057699f40a968c81906edc3e915e04de881dd0846895aa8d78d28537ffb26e6ae6a3815d3b19d87305cad509bf3f38c0fafcba754feef37f4328daf1813b9ce55d9f1df540c91ed2fe37b1673912cb41689743cc12ac902d9d3337afcda3a4fdaf9be992cebd71b47fe45eb4a965cb07ae7b315f663c6e681e2f443cd371a6cb8d2e77521448bdd11886036b2f911ad316e04f40800bb8002f7fff47fff180002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7708043608) (instOfNatNat (nat_lit 7708043608))) (@OfNat.ofNat Nat (nat_lit 7708661393) (instOfNatNat (nat_lit 7708661393))) (@OfNat.ofNat Nat (nat_lit 1127095538220047698716467615176063623944820658305995494970530628695402234843506028436501965623967857441725973844479588475137655853077274463339880910194043383224068880554329192589143503842697134779970881928393099936002934688723683282182882044587105321546955645901883855538797117340711680844434999455547724905086116926413497975730235061260022240298069397533391116025339366759912457380581844363341156653978525207723030424518343311701666795395201939067061429998911811205081446358173833221631141753265831219271737242867444480163786434220836642460537817316384178547675942895301920196379192099468176202554287415650774006485730139224315476577084822987596611162182270034872741693383408212345467615078398962124273920553069979963768611199325935017371452749624950704326774245471974853646465749285085321907520557660161566456410675946348594432366477793682900095721878159151446802208742588382725619568933772820703108873642677176424418165685885694194030654517684348049444480633336770347794546091752809373404486844535028764870176393136932953384967209830949158962640590062637441836483079041684799871049011671613541058850419874066981548408892461342052447910832959779811204991510210221105490788511445561669327236423526873444012388481057099128806158642901935047268420810341240310948526046528633943118267397473433882998433982911273850484405687605861444787852769986933929037834173325830014909878456462931935138085950636165822073486935908001922970880237259227419733903898470992832096929199679931599407036924427386539613212812426443030341543168708032900588488729977896085264298376933799087110721583921994549411694840129696245974157432031827701894940337492001390570903878703446261993782844630011586157713935605210993651925004123934304835561759184899205862010230631244713279723395182496974015913049599453410295534960324594667817408499812509886587710184004435166384701380006607077982021556751423664010801290845861458343597524472246008700458671178628693516141279541217026228805509846102416672207743489152343993927355995283679929548896779041309420877949285117873435049105581375303804382795178269261309239063813386059222995166620234069392794265999988478128662045136348541708360805830877800484963714087155595066966161873516081611878970833317784094914344395771779526322348654453102270976333788620417589467714811960859142530274599182591095098613649951659748847507834856791101881468527572919525945483008830553019606930714254220503573562852603781330141766389953991613702902340089118262729516027366265087946188726476733315450954087610706103505046372940007937240653012773220061698548183716179868280395258601563695714186577531483370463004985769092155479182895554359983181257305980997476683941720432642636353709873588278662666741750803021776498894607184357579022547195118800895465187239860669599721075807574717212568092978456045477973940389536844295117750763530502081121717151992987109165092569776793313363478126845683012304866924478206978563063358043594987107137578518042223834241727505155211972625071494470467965180276536118646075655061630253635176055824336445796776271680022450185985256854805446122337700401331868082299526496340163617140821293683426583736938737437083646292846246215185024293763534148562289971993158282325857282908541825059722117689030509565931804622727169731389471612195249718932776560809928097345383898522093356771008809045278301537456505994166024617126020264508506197009393281706033762772882881594509833607297596173541307612404369102951106630197931472366172374330161360612492507524569235457) (instOfNatNat (nat_lit 1127095538220047698716467615176063623944820658305995494970530628695402234843506028436501965623967857441725973844479588475137655853077274463339880910194043383224068880554329192589143503842697134779970881928393099936002934688723683282182882044587105321546955645901883855538797117340711680844434999455547724905086116926413497975730235061260022240298069397533391116025339366759912457380581844363341156653978525207723030424518343311701666795395201939067061429998911811205081446358173833221631141753265831219271737242867444480163786434220836642460537817316384178547675942895301920196379192099468176202554287415650774006485730139224315476577084822987596611162182270034872741693383408212345467615078398962124273920553069979963768611199325935017371452749624950704326774245471974853646465749285085321907520557660161566456410675946348594432366477793682900095721878159151446802208742588382725619568933772820703108873642677176424418165685885694194030654517684348049444480633336770347794546091752809373404486844535028764870176393136932953384967209830949158962640590062637441836483079041684799871049011671613541058850419874066981548408892461342052447910832959779811204991510210221105490788511445561669327236423526873444012388481057099128806158642901935047268420810341240310948526046528633943118267397473433882998433982911273850484405687605861444787852769986933929037834173325830014909878456462931935138085950636165822073486935908001922970880237259227419733903898470992832096929199679931599407036924427386539613212812426443030341543168708032900588488729977896085264298376933799087110721583921994549411694840129696245974157432031827701894940337492001390570903878703446261993782844630011586157713935605210993651925004123934304835561759184899205862010230631244713279723395182496974015913049599453410295534960324594667817408499812509886587710184004435166384701380006607077982021556751423664010801290845861458343597524472246008700458671178628693516141279541217026228805509846102416672207743489152343993927355995283679929548896779041309420877949285117873435049105581375303804382795178269261309239063813386059222995166620234069392794265999988478128662045136348541708360805830877800484963714087155595066966161873516081611878970833317784094914344395771779526322348654453102270976333788620417589467714811960859142530274599182591095098613649951659748847507834856791101881468527572919525945483008830553019606930714254220503573562852603781330141766389953991613702902340089118262729516027366265087946188726476733315450954087610706103505046372940007937240653012773220061698548183716179868280395258601563695714186577531483370463004985769092155479182895554359983181257305980997476683941720432642636353709873588278662666741750803021776498894607184357579022547195118800895465187239860669599721075807574717212568092978456045477973940389536844295117750763530502081121717151992987109165092569776793313363478126845683012304866924478206978563063358043594987107137578518042223834241727505155211972625071494470467965180276536118646075655061630253635176055824336445796776271680022450185985256854805446122337700401331868082299526496340163617140821293683426583736938737437083646292846246215185024293763534148562289971993158282325857282908541825059722117689030509565931804622727169731389471612195249718932776560809928097345383898522093356771008809045278301537456505994166024617126020264508506197009393281706033762772882881594509833607297596173541307612404369102951106630197931472366172374330161360612492507524569235457)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece281_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece281_q852_oai
