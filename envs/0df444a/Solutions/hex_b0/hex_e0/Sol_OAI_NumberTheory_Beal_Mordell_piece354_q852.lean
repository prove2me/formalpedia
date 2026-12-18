-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece354_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:44.949262+00:00
-- url     : https://prove2.me/submissions/7bc7baf5-2946-4020-8442-19ce78515a3a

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
private theorem piece354_q852_oai : Chunk 11597544616 11600178252 :=
  certify 0xb08648e8ed8b2d5b304047a147b9bf1dfc9ec228183ba2c93433ffef1171c07fff07ffdccb441b518edf222231b9600a78c98200fa8c5b13140171936a5c14c2a5b38e4819f4db6158b7939437f1c09d0565aa0c5f10ec88e480bfddb5d7ff2ff6dc0af05230a301128d8c22806ba270b66a18c490fc02d9eca59d04762d7604ab5e1d2167b87be7bf240ebcfab38fd5e150f286061d4eb2288dd0a351b83ca578837b074feeb44234a3f8d5ad551bb167f5442131faf4407ddb304a0c5bef6ded8d6a5f6a26eccd9e97240b616dc16778ddc56f4f96038820db2442a8077bf009bf28bc2cf44044b820671679a80a8b8690cc3009edfa1c8134fae40f8a04a6fcd165bfdde406c302ba38a3612933a91e0e3803556c7c8e02c74f3d0c0c169460fe10681c27e281486d3c55a47c83a12c501d5b24341f2d1d05112920304942d81b624d471f140a5573c75af1fdc05d18e00c7aea8523530d0804301f5cd549af2660494cb9204003e3ffed38702fd21513aac6fec70092dae1236428b783323815d7d66a0ae701b37d684d0307497720b0f02bd6989204e7f81b8db796a5c611402f9ee01e3d04c890db8e04302df6e3bec805f891403f04bced9f19a955988e066bcd4fefea35c843f02a04122bde6a4bb7b7a3813c48fa0d327c9d6d971c0ff36e59cf3a0427d4860740b9fd1954f62a09c303fbb27ad2b281a85882061165843eeaa88cb44303601ecf8e90e4f08c8202caefe9b5b4f6e2621140ee1e30111ef789480c8e0678b8dcedee570ce3f039120b8b49181d45b7e381a0d78c5df2c72a33d023bb8a62fe14492b882032cab780f0bce00316635c57032b6c40b9ac30869f773513757ba69b8ba9c70306ed22937f28df77a05bd593c4765f60df531240ad39bd17370650a1e8195be0aa7a080816ebdc9030f0127fb972d6117a06ccca6236dfe79a3b037813c11a3d3f86dd8000b15f9ddde73e83d02a5aa1cff4e07af188200f9d83879a062afe30406e0b08938494626c7e072800187147bbee04f140c0469349b332031820812c2e908106891906fc0b2a77d22f9dc9c19cb8e04f5c9adb526a47a3b03a569770fc94eee288201b744d94baacda95784700d1b8e68088c28f6e98a06ec0e9c2962233b5d9140d85322b34b752bb748604fc73e70a6cb236508d24009e8e6a7caee21002081dfc8d8913e7897be631c070dbeb3cf11e034f922812f4c090160028d24a4503ba73611b2aac97e7a06397ce07ec8c20f19a1240d5073cb9772333ee658e0573b716f38661452091406f63e1a46f08436be164810948e4cb20cc2990fc093402af2fae4c12d208e04609d32706f8e5cb7d3240db0bd72970044cd7d2280306880dd6b1e2ceb131c08007f7ffd84788a51c740a009c814fd887e36e31318f2232c0b44af1fee525f583d46481700e5b64decb7fef271c082c8a31736de96a518604a830715a8083dc3a3140a476599e9aa37b2b7e0616ea71aecdb3c5daa32408010b7b6b799119760342fb1e1c11c293bb01994c24460ce6b66700afbab8195097433e627deeebe80082800457fff07ffeb80003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11597544616) (instOfNatNat (nat_lit 11597544616))) (@OfNat.ofNat Nat (nat_lit 11600178252) (instOfNatNat (nat_lit 11600178252))) (@OfNat.ofNat Nat (nat_lit 97007607582871251432132295865086440966127301672618896490266134380976993844510001434061187838655047677953939322520250215493084741443045908310404168595615423768918914022508113842533993292426048356012158409675650411583420643637671951484138982073682939224383356809438684646400284972738133186378119960206442579667882104625643941432075106009209577795755652913188524436004683473637068631467575151895859171004357008364769063783628412553140766595125021857064697980228188523354757438582271239182374282658620988212167234412668336860310825513796130102770587554090539882120641521845477698800789131071985430467502927227464867252395872670911629574315665536968536077980979174767208872545339274537205160885393206988666627006216297909935722006591232980931472980412518095574314958182754853168469932712979470975968574247996460804660335917179639834368352501657890170402539455290298347484371684994315351429338639490346212572407583810257294758810139965553249441602746103372282289680554728417641469547358097213468173316618574589640945470963033535337113617982039714732536114604811428288127240926427494691784088739079369007367036159837104670927830025128951280486830340562856628515871854421040180312875658389424727909723939564178342383469418211259979910429286614407290492770252504379203847751544282264806782328534947274101415996003744638826003427821657469577501287166249824945264205279026393237274485218674657279213066670795173142242028763731912709451323185147601995660159945971148190335664444327450056953905636956713748670011885591653453064007942029235645157367927795704613676108493748650179885823256527798193366676609743568677415363735441692845812141941285504875063258410880099583865571564365004220354616894480253919656481164346197377811308774198043827632045154272820851233823751922900444317431038824431060424827038808461833096282298632096858959409790410106749910636307830694276198176798174142330294168754031707341200911672054844460849572260574158742570441505336322163657299640156528354964408575291172769168614759139021719686063247927618178403135068060013347773942127382749367330168603550943403340544424539319777592427965692126420253242485280975752089892051119266592346795017299898082095155367177910579362243672318565460549394743170587337241796258967152395163368402049499853935107456408524352029823614115604543218289411002278275203420242132655020080446463031246705698367649309246242054108946086339118850393295542028250445544130150845235767060371324721720810101703320264502557332569502048756045574836002032644888431396022050701586409203762627801656047263576624564523754687411107761094892616394434282726905469126472618838651771668937674808789296066819863895218158650785529645725448234517385716235016662552039431337434206582344052708781347153144221984142917634) (instOfNatNat (nat_lit 97007607582871251432132295865086440966127301672618896490266134380976993844510001434061187838655047677953939322520250215493084741443045908310404168595615423768918914022508113842533993292426048356012158409675650411583420643637671951484138982073682939224383356809438684646400284972738133186378119960206442579667882104625643941432075106009209577795755652913188524436004683473637068631467575151895859171004357008364769063783628412553140766595125021857064697980228188523354757438582271239182374282658620988212167234412668336860310825513796130102770587554090539882120641521845477698800789131071985430467502927227464867252395872670911629574315665536968536077980979174767208872545339274537205160885393206988666627006216297909935722006591232980931472980412518095574314958182754853168469932712979470975968574247996460804660335917179639834368352501657890170402539455290298347484371684994315351429338639490346212572407583810257294758810139965553249441602746103372282289680554728417641469547358097213468173316618574589640945470963033535337113617982039714732536114604811428288127240926427494691784088739079369007367036159837104670927830025128951280486830340562856628515871854421040180312875658389424727909723939564178342383469418211259979910429286614407290492770252504379203847751544282264806782328534947274101415996003744638826003427821657469577501287166249824945264205279026393237274485218674657279213066670795173142242028763731912709451323185147601995660159945971148190335664444327450056953905636956713748670011885591653453064007942029235645157367927795704613676108493748650179885823256527798193366676609743568677415363735441692845812141941285504875063258410880099583865571564365004220354616894480253919656481164346197377811308774198043827632045154272820851233823751922900444317431038824431060424827038808461833096282298632096858959409790410106749910636307830694276198176798174142330294168754031707341200911672054844460849572260574158742570441505336322163657299640156528354964408575291172769168614759139021719686063247927618178403135068060013347773942127382749367330168603550943403340544424539319777592427965692126420253242485280975752089892051119266592346795017299898082095155367177910579362243672318565460549394743170587337241796258967152395163368402049499853935107456408524352029823614115604543218289411002278275203420242132655020080446463031246705698367649309246242054108946086339118850393295542028250445544130150845235767060371324721720810101703320264502557332569502048756045574836002032644888431396022050701586409203762627801656047263576624564523754687411107761094892616394434282726905469126472618838651771668937674808789296066819863895218158650785529645725448234517385716235016662552039431337434206582344052708781347153144221984142917634)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece354_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece354_q852_oai
