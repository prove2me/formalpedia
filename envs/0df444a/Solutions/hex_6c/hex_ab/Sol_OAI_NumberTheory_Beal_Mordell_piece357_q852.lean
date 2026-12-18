-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece357_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:48.261056+00:00
-- url     : https://prove2.me/submissions/adcee1d1-b57d-413f-aa84-2ee31a56353f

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
private theorem piece357_q852_oai : Chunk 11604729320 11606572552 :=
  certify 0x42d8520f4b2997b7ef8a06c3592be479aac405ccd7ff11b2d217649b74dec81cb3751745ad1e3b8fb811478d8bf8250a018a07e8d61d62164238dbf017a03ffa47d3606992499a206822d732eb9ef2d3976e1a3c5bf76cb0159e481d4492d7757f3328d9f32555e034981b1d4f29d344dce54b190d0c8d72bd453ed1b4d503b2da5b9ebfc2c69d3f9db1d8d4d4e084c5e3340b0906a971e65f65c8059a8f6e0edf90027d0c0b9da8559a26e0dcb7384d86b746149e22e93058300878edad4cf54c2c03d6ec0ceda5beec819def2a46a65e66dbfdc2d7a494ae088dc8171ee3d7f3b119e1dac500fd652fbee65b9d720681670d677afc20ff040c8c66e5ffa784e32c1a481f2aa5f2eb419038ec08002e7ffea4776187d8cc21754fce48114cf77291de3e2562a12c0cf24455d2b2b2c4e8ba481c9bc2bebe9049be241007c2b8d5935b9cefc249207bfbe9f0e916561f35c7023f9834c8e3589b6482380f20d1ba58c3b37cab5c9005b2e3c6dda0839a292381297dba4d781c6e7409c902e57f7ac3e5c6a403523814a16ef51309e32e5a11c02f10ae5d4f4883def860150190cec5cf901e3f03c7238157b97e0dbdf812f8d9474f09f1476c4500965262511bcd7e102181b2f67d6c3819e4c9b0c0e9d8b70f71fd6e11e81ed01c81f53fafc31c100f1ad13bbf177fa1d8040a7abe518daad6ec0fa39d46a2eb1ffb271c960643373519f06af9cc0133404e3bc6edbec8db2dde2809e15cf3296de847bd035d3cfad99ee8fb9b2181e127d40dbb1f3723d0312dae19833631a1d8033d68c04e7a1aedc0f22eea7a7b6c1f1c80b81182f1236b39af9f9fa55032a56a3c46233197b59ff2f089eadf875005cd03fb682bf8a98703d982064bfd2ed3b4049407047037860e7ddc4276b81f807f0d9da2f064d138591c0d9aee044dfac38e30bcc9f4e7262f5fa7c749991e4a164d4d015eda798a24e49a06598bd3f039ea32e420c20f53c28a83d912381b955d452b719e5b90381d45dd2ab9ce6cf5a51b41aa62e7e92b0050e53f0b0976a81c0374dc51dbe0cbce9f225bd2cd720bf9424816f24ed0d554bc20ec0d6fc3ffc0bced5b2fe281a1b02210579800725c5021b626bd430776b72012aea5bb5269f3fd10403703bc5467c112876062ab603c24d9d11170408c03716f9865d881169607b5982628dc092bb9875d2fd1c5c8147f08d6dec1f380010c00c2a6ee34fe01880262aed14b381f2de61c903443e941a36a1d536dc920253904a07f1f27218447039fe07eb700de8a1d81a63147d419661d3dc892c07a324c7fe1e03a91e81d05d2eb3f25d0516364902bd02d47c7ea0eac7a0033dc40164a9ba0cf4066fb813f16e89841e80da4b597f78e0dfe4554900cefe40cc59ea5977a07a75fdaff1dc440be91405ed6f6f7737ff27792281000e6fffd13bc16d3eb212fbc7cf1c0e22ece7719c303962964814b1ffd306c13cfcea352c0d6ec33e938b851641864819fd2aa0a30711885d71c0aad8c3e9f838d6148228161efc083684ac662b0c0cfce1d793caebbf67e0003f121b6cb9090d7e524035626a890a1dedd17e035e1d2621fb565a9c652408d4dadd1ef6a11ce898e0694680b116ab3ce0f4020653f88be013f4f4c6e680ab0fe0cf31f48018748e65503443f2c9f1ac961e107b22c85f5de52dd040e89039dad16258819325835398bef573871c0e5b923fc749b7b39422818059b2e71adb0ac3d01a876e1e25b748f07d8a06073025667abcc8af4080073800057fff77fff380003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11604729320) (instOfNatNat (nat_lit 11604729320))) (@OfNat.ofNat Nat (nat_lit 11606572552) (instOfNatNat (nat_lit 11606572552))) (@OfNat.ofNat Nat (nat_lit 575260550680141444846571085841294804187632725211013493724679736375628039288770237167623915770501587497198774708467167211956026990064902145517104940490872840412566332312572355212942828324149609359367574713663401324807074067667738185961317808717765807070181697734883175138656282150102101103778619800361428399898920073721513730383170393908710785136269892922396401119335410641126538859830635612692158642184066193870597700572300468304268203665099693678885189325360927527930906347065903716547630683171696513578085826517148324179445640652872806751005645839543279722165922223704148707504340481523600407097482037200435507396296274240011839986205096689199131605955420217359093208680439331289586380597749269925175493522559990334244266212294132936328170356928725518373911353249969231826002380289945855177011015992818528810947869458078905332651166231781494266006724810514044454995681398507922848683124163924425199603381705854454453165923205681362835567865499901819816482342469366567786560300117429935045881922918537709569894507861506516971947127842673001198983019063713939899057794691569274228206940249142939949876358437696314954801818613569567877365890633371377565587742482185961249575109999149515957260190044473688343173376149281410626951150324716470432275826041380899265631395997993586194678647534647479334598747490461110061112507344307922252773712932941386039849670103347419764269902339384182714085151180992654563656782253804320143498188787180653098007019564934116244009348789265700643450747017406186193184568556589298549570978570169858176890853257547138356662990653830527419604376175976885452235599332019710435351352986995058205096329529500733614825944605940290894237961728623713429000358705699591930923900978024514189839908253012985222512526335320733523552103244825654980643657423979655353110221483670270508245052009621054360056426702164965014012073606613092058400125992969421882989815284619554874653624539159700602533894797061409782828311941191445687650713364933844359971299291442223469951674181833134013904650756815830998692690323134847840359785289664698616807905417499961173257342412216373087104279805563297635898626520459654757706034086063675676011956726972085118898094040132496370531354869790243822231374807110101758384433083918182363090027108693745198280899160711234232610790093601579855646845731441000586455246345569404249475470542776749080510794770730270823800333363418517899285263874396473267848866015751938076551595520897632970555364209466176955323740852708519083105096115894826653791428131976070218467732529163452831105495123317514902254127814459682935628639975258562596403378035193432382663742530351929109793323154949840229972187900973243127715394042632491111039063289121058390796045189944921498523776134839705816956100342097375030727377928552845436535320146679123933010073968808759255649411880980844109097860375459804302998388811262640883581337894002860061694713972674963607595800013661211290411648855811424678300843524771259118317705521248616303476090482531358830514213747887866825040789937786219013889116103737116874114495231368711705111206572246593212135770836860955787266) (instOfNatNat (nat_lit 575260550680141444846571085841294804187632725211013493724679736375628039288770237167623915770501587497198774708467167211956026990064902145517104940490872840412566332312572355212942828324149609359367574713663401324807074067667738185961317808717765807070181697734883175138656282150102101103778619800361428399898920073721513730383170393908710785136269892922396401119335410641126538859830635612692158642184066193870597700572300468304268203665099693678885189325360927527930906347065903716547630683171696513578085826517148324179445640652872806751005645839543279722165922223704148707504340481523600407097482037200435507396296274240011839986205096689199131605955420217359093208680439331289586380597749269925175493522559990334244266212294132936328170356928725518373911353249969231826002380289945855177011015992818528810947869458078905332651166231781494266006724810514044454995681398507922848683124163924425199603381705854454453165923205681362835567865499901819816482342469366567786560300117429935045881922918537709569894507861506516971947127842673001198983019063713939899057794691569274228206940249142939949876358437696314954801818613569567877365890633371377565587742482185961249575109999149515957260190044473688343173376149281410626951150324716470432275826041380899265631395997993586194678647534647479334598747490461110061112507344307922252773712932941386039849670103347419764269902339384182714085151180992654563656782253804320143498188787180653098007019564934116244009348789265700643450747017406186193184568556589298549570978570169858176890853257547138356662990653830527419604376175976885452235599332019710435351352986995058205096329529500733614825944605940290894237961728623713429000358705699591930923900978024514189839908253012985222512526335320733523552103244825654980643657423979655353110221483670270508245052009621054360056426702164965014012073606613092058400125992969421882989815284619554874653624539159700602533894797061409782828311941191445687650713364933844359971299291442223469951674181833134013904650756815830998692690323134847840359785289664698616807905417499961173257342412216373087104279805563297635898626520459654757706034086063675676011956726972085118898094040132496370531354869790243822231374807110101758384433083918182363090027108693745198280899160711234232610790093601579855646845731441000586455246345569404249475470542776749080510794770730270823800333363418517899285263874396473267848866015751938076551595520897632970555364209466176955323740852708519083105096115894826653791428131976070218467732529163452831105495123317514902254127814459682935628639975258562596403378035193432382663742530351929109793323154949840229972187900973243127715394042632491111039063289121058390796045189944921498523776134839705816956100342097375030727377928552845436535320146679123933010073968808759255649411880980844109097860375459804302998388811262640883581337894002860061694713972674963607595800013661211290411648855811424678300843524771259118317705521248616303476090482531358830514213747887866825040789937786219013889116103737116874114495231368711705111206572246593212135770836860955787266)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece357_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece357_q852_oai
