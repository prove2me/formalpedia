-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece504_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:58.811371+00:00
-- url     : https://prove2.me/submissions/247e4617-9964-4309-bd9e-57adb9ab65c2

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
private theorem piece504_q852_oai : Chunk 22836699400 22842246348 :=
  certify 0x291a3be2f1c27da8bd00269f9f3b4755f55d81900a5927ab3ba240831c0d8c57341736abb29038e0410ad27cf342eaf12c302caf83256e1ccec07a8a06ca6e27da911535a5c300c487d729109ce8476181e9e8a68c6f5a674ec0e8e3e7967b40f665e81a65baabe9ae34cc0c10388e58aa30c48d6a0764c217133c7ae9de70cb030fda305e92e9214782046e7e053b14bde32f406c5e4a0c5982cb508d8e07cfb46158854b189bf0374bb8e0c7d91a0ed239200cbc6ac0cb6efc2e409e505471be15ca6ea799603ba17f60f4b5f4fbbf0331c1429b6d422bf7a01421c3bf6971b6acf040de9ef82db507a67ae0810a3d7d6ac8e8e28cd0c02ca7ff9d0926b76e0165b60a51aa56029f0402014fcb8427c0cf5c860500a0f1adc76c00dec303e59dd976206b08a038a03954d3dff29d8d53cc3009616514817179149820479ead99f856a33b37140a55efb74934005a807ef93dbb515d9212ec5000a2852bad069f442b8a0116d5e66377fdd41e9140269453c4ee101722786061b1da0b6156f75157140c7ca5487a4b5d9a7a62810006afffe5bbfa4c5bcaa952fd031c0ec23b2e78d02e9a0b2296060e99cc7bb9508237cb4b0009564155d7d3f974d8a00cb638040e3c9ebcbf03e59fbcc5bc1c4bf361818bbc3422a5f4fc7afc0cc88332fa5ead9cc386034f89ac2a72f61820dd240cd3256085b73e61c819b82a6b58264833cc10389c7a8d5a30667a2e8a045c030d1695b0916104035455c5e4e728fe76072f59926d48d6746ec300a32bfc4eafe82cd078a07a7b88e012f3ccaec31403c3d4355caba812bf38e021f5c0b6e42e053be6c7000eff7fcf469b032d98a00da84081c8650e09e314009658498b6098a9de8100082fffe32ee569936fab949871b2c0f5c547c6f4cbb02f8bc9606152c1547a0883e7923cb01e7a0a1363d51c8788e9206c229bc2eaa05cac7d4700e5955acb530ea3c3523814bfbfaddcaec3dfd4103f5209baaaf8a89978207fa2955676b905a4d4303cf7d98757d7007d061819bdc32a463a7a6fbd02ac2c9835e58a5ea7b8a0300840e4f91f7e3eac30327887149473ef6b418a055ca278c6fd8cbecb040300cde11aa1bfc02a0803330f7dbe64aabe8531c0e158e1865aa3cda81bdfc5dcb33d6a48bc100e38f94ee51e9c8948200d5e731f228a3eafe4302f725809de8755bb5a181db85e1e5b5fb6badc101633e88b325ea4985f818b795b30e16a66f59c5004dd2000193c3dcc0e181b4f377da1c93e4eec09c7612a71a81301dd78e054719bf1f4aee2d9b1c703efc1ab04ab71d065f8181cd2cb639135edf811c029d582598f39b6a3ae281c0bf516ac4c66236545037951db555d3620a5f8a03547dfd9e46d83d9bf021788e7406abda1ae76381b09e7c7efeaadeaf6b1c0c5808fc74e4c71cb7e01c428458311c07d7f71409b74756a3caa22e54b8e072a2d5582298739d5c3035773d5c0a8171f3c98a071fa1802554a54541c3018e447ef2387de411a592040021bfff86396c52e923ee33005c4b018b36fc5feeabdac2da381eb366b5ee2eb0f4d191c0d666a14b0aa99c09162812f5e8598d638997990c0c5884e13e27c1a8ab86071fd74ab753e42199040b2dfe124a2b06cd578606e348d82e823ac4080045800187fff47ffef80003800018000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22836699400) (instOfNatNat (nat_lit 22836699400))) (@OfNat.ofNat Nat (nat_lit 22842246348) (instOfNatNat (nat_lit 22842246348))) (@OfNat.ofNat Nat (nat_lit 73937795983670816173022018428538088564583924774655080607599934781382248075077944227354181199269022910516623422267489974407816119848556957276406137748054151196729099423998378957349634740934245638014043062697826908307734411633901318448051877181526169937040390595351922911569649844759507996036115598786480756344969400547174837813215143602558302745677619915631835166199443537145824941796723522870348726229355000203720212727277939297543733695418825147386508516907861880853292292830536590489017926614401890328905969232299788724829569394224486548431348490986144825598423897941214372665154307632370709474308797317340597126442074878724260421165798021152440345957306549483048196715797260900428873304911803392296185001849931329168835084151721415716588727388269991164168016596957808279926813222773163758103773435836740798358891704351274316595807221219608389903539374970535269886796317156551150565706248818012552358748048469303451613787088868484324981637436896846762756250429508412108024397704125773718335298211226196418135098718707365966654021143694495431731079130894127484872331628751769020658968169644865375903405604035217114995405578931727911895024041125045109784239809541331783570411334535509095625905455547376187031922974250395386277681821386120535030372734628409921813332690594827074303096162214536060014775442158997458712105154947428321045858950789156067960949614233791345140779154262217836035472919397838927323629822719526385672099324088753004265031387504893516194595255244924401039859014418227469083184549840515874211485690766182875755446322204582195993534309087031980523798588933434664182200563337870139871796035465852724991128544222759352162266458089092475812739191462771186845900135632106782837051531808466523313020030215293814055961678909653734803703657272761904672928992521682391230393563680465567277494477542316605437456810202841340597017802249314157406401547717182847573671529738952997233651626021956628674106406362380677212042463517141557889260574660613452372224556025367951745084172186393414028443355683703065057215274056503293038694137015702773543269380711254846855575360000419796931428669526970485828630473361661775806325487231232515200754687114817346791202036072754138695071170715613864559962627941714771130171737607191573876079560590900256880759439247400900641388016386436224709642588364912079233155490770470903582429995285460610151980609546590720138409444931282190989968434050791581371295806998897149421691833201018944172862605184589961430974767188411005676968428311997985754559150626828395380190535836478562935813656352459937881010469971997037066612029368164772765170167002154459586559958011405260666486514391092585919776336230039254197768541625852899146918220204663120391988607595851601443171598498636725086183932279787787229822968169702958286909248496205398276866732026642947993371392121786874671280384643719102613254311461335655899836168270384197855021568533076639749) (instOfNatNat (nat_lit 73937795983670816173022018428538088564583924774655080607599934781382248075077944227354181199269022910516623422267489974407816119848556957276406137748054151196729099423998378957349634740934245638014043062697826908307734411633901318448051877181526169937040390595351922911569649844759507996036115598786480756344969400547174837813215143602558302745677619915631835166199443537145824941796723522870348726229355000203720212727277939297543733695418825147386508516907861880853292292830536590489017926614401890328905969232299788724829569394224486548431348490986144825598423897941214372665154307632370709474308797317340597126442074878724260421165798021152440345957306549483048196715797260900428873304911803392296185001849931329168835084151721415716588727388269991164168016596957808279926813222773163758103773435836740798358891704351274316595807221219608389903539374970535269886796317156551150565706248818012552358748048469303451613787088868484324981637436896846762756250429508412108024397704125773718335298211226196418135098718707365966654021143694495431731079130894127484872331628751769020658968169644865375903405604035217114995405578931727911895024041125045109784239809541331783570411334535509095625905455547376187031922974250395386277681821386120535030372734628409921813332690594827074303096162214536060014775442158997458712105154947428321045858950789156067960949614233791345140779154262217836035472919397838927323629822719526385672099324088753004265031387504893516194595255244924401039859014418227469083184549840515874211485690766182875755446322204582195993534309087031980523798588933434664182200563337870139871796035465852724991128544222759352162266458089092475812739191462771186845900135632106782837051531808466523313020030215293814055961678909653734803703657272761904672928992521682391230393563680465567277494477542316605437456810202841340597017802249314157406401547717182847573671529738952997233651626021956628674106406362380677212042463517141557889260574660613452372224556025367951745084172186393414028443355683703065057215274056503293038694137015702773543269380711254846855575360000419796931428669526970485828630473361661775806325487231232515200754687114817346791202036072754138695071170715613864559962627941714771130171737607191573876079560590900256880759439247400900641388016386436224709642588364912079233155490770470903582429995285460610151980609546590720138409444931282190989968434050791581371295806998897149421691833201018944172862605184589961430974767188411005676968428311997985754559150626828395380190535836478562935813656352459937881010469971997037066612029368164772765170167002154459586559958011405260666486514391092585919776336230039254197768541625852899146918220204663120391988607595851601443171598498636725086183932279787787229822968169702958286909248496205398276866732026642947993371392121786874671280384643719102613254311461335655899836168270384197855021568533076639749)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece504_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece504_q852_oai
