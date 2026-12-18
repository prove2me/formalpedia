-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece297_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:32.75369+00:00
-- url     : https://prove2.me/submissions/dd372ca6-9c35-49b7-a4e8-468a71b34b2c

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
private theorem piece297_q852_oai : Chunk 7718851828 7718953348 :=
  certify 0x2b396d32e34b70c158cf2c01e1a829caccce4ed698e05cff16c6344b62b26fc701e1112dddddc606a7139201f7766b3a5b03327cb140e2185f1da35f84ade815b1440c469f58e60b1c902c4b3190942a4a9fc18a0082526a6f481ddf48fc7015cb10546c8629eaee180dd64f0efa54cd5ebd033513dcba7474a2a0618003f9c28e81ef2615c102d76de5b0ba0e9b8d963819412ef6242a5328bd31c0711fad66b4c33ffc91e4810707aa16d9212c6a871c08354b9e250e5a83cd6280dd8900f96e0402a830c05e51e265ec9477fe3b8e023b9207bda910ef8bc3026cca5d1d47e9bb958204c8e549f34a8418fabc701ddb6bc3ca0bae03ab6380a13c789740ee450bf0c06861a99fa2d3ae2d7860741cd60ed098bdd49c3024bc1c6b534b8ee3582069595243bbb64395f0404599f454ad345cab98601237667a59d4e0846c302cb3503b59fea3ba182050016fb4510d55512c30148201a62c3aaf63b618155966edf5ed452dff0c0d236b99d384dfeac6080cfc0d1d16e2b0ec330c0245db816f3b7d7dc81c466fe6375d61db9010b2a36250db3007982019b7d43a1b84d06e402140991c11c6d67de8172057d6ab5982118c1012c5f20e519ae25ed82044f179436dd35bd4fafcb01d482a38d045ce7d782051414ec83ece02d0783f3406829381d5b1ff89c60818a5c629deb11e7befc08a89790aa8d9601d7e06883ba997ccba9c0335cb00122e2514de753ba41b92028d10752a6f8d302f4023546e589b482cc8027960659f7591b817fb4ab4f2406067bfd41b79805c818d01753e94b092cf8c5007e631b9092dd6db80bc81ab8ad7777c8bd020c1b39aa4966d45d80b7bd93faaeac824b36c902657ec5635de259855992006ee022654c226d40e3ed801a70609566d9e4805a619914cbc81b33571c0adb88c152bd1935c8025ce7023b04830b90364be6da3f814c45d80b53b27d1655e8edc02423c92251abf2897e019987edb23de99fbfb14005ecc3265922d19306280b5390ab69ef8846ec018490bb74a32a86566281015203b4e6ac4b6ec00bc6cc9bcbb4d66014bf1f2bc6bf076a6d94b44086ca574aabf462175fa01e8a592da38f40d314035071a14853987dad86022eac6159b2a59920b463b540b3b3afb4d3a361dc7dec2e5b0d3133497eb0c03bfcd638466b321d362808dea6f9cecd3f7aa3fca475c08e91716def65cf6df9d569727883d4e77f04028e6c205926efb8847e1afae05d5a6b94da7d06b6f8e25a20642a6052d7b76580992c94c11dd15e668512375c0ca59e765b2e3cf6de095e55095850a16e2c30095f41fa1fbc9421e15be7813c78ffb385227b4fbe28632326cfc13a477e581c934e902392b0e42c101ea1f2e7f50a4925a059200575f9541bef40ebb00eddf44efceb3e3a80f5fe980f8cf6ab862e4eb4f07123e92dad365362426580bfb477ea546b250bd006872292d3249462358a03d0c9872b32ff902f40474edab4cb48de810d9de8809976828091eacf1c9abb3455701f3b42d920211db0e8694da7c88af0cf01c8d2bfa132231db732e6d2a02f0759010c100dd866d14cab47d3063be6980e149715c6fc4acb95823272159d7ab8f162809606d491f5d044122ce68f5c0765ad8d600b48da72acfb3a66aaf291f254c9012431f2240e854aad1020e9804ba6f273523eb0ee32e78301440cb85c98a072b63cae004f309ef405f27f4616c178ab76f8e025ef15d6f71b311ef401a600ecc01bc0a3fe9617a60157e0b5d314a4b2ddfda3d944a51cbca976380b606613b1db6809bd00ce73919053aaf86ea243a06d81faa4ab0254a8faf2d521634aeea54eb8a0235ab8751392d4abb000d6d7474330a58e1b779a0289d10ab68d5f12a5f1403ce4176a514acd6da7536880e5c5dd436776bb9ea9478408d3368f40f0e681a1ed4f89309d245530c02c7fbcf350adcb14ca559a605b8d769a2056b3910b00040244f2b2801b66802058ae8aa4891aabd00e9027119b29673ad361f698100aa5716af2ab8800a78001f800058000380002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7718851828) (instOfNatNat (nat_lit 7718851828))) (@OfNat.ofNat Nat (nat_lit 7718953348) (instOfNatNat (nat_lit 7718953348))) (@OfNat.ofNat Nat (nat_lit 50965627606629614986185118156684339663754191406293387363550020255844003476501618093811234238284489357799164844880721746269564726480136187857392309430566758044736352040924885410879900764504419728271712267540754157641881533599820419957496501474293831130381229780527870272530921278348490697615413183903984180653398825999408098292983657701826285712793334401164348606326581670761063602211932876509857021199019242452933213818685958262637294818789518296459698346993979327581950723622840101402373485601635988637598414506676716383163239040355392459510254841532896481348598877752492151723388045268033750733587752469083910892022906951768009281717053649424747144480645283876731025958601340108421896647189358664259511766580911530481740989347153553854279125262628672146820964156592167076855149339249117017089291988785277650837152480761944571665222309542289546492832304223655282846371137888808950125925805120705091400863243893165173724880187253363927582500582345575602008939110753536042155893667336682860857337543565206453827364618137726742817515706794528746748544157476578036218675270418153782149061554355302667288162498912100815849963239246344453255814604976823856883210161416093090336972252519567778702546077441575930020749251412930841971508797673140155488241828405436824247060038925755600687848682987048152487325997500785077279713977108846712230204245342021511099230635814514034009605738096457130265806823594603666116698526893357538080876905865717296456367228631541299405925655931506096980411186071414629407329046581642707286280633017339350465027812811635505537617438386194218466181172041687063976383529382120418169518425654088237914179152331477955863555436822283028195057318789009142428101165950759288913310038096927903541460085081908464768000366398869120280433838946237767731184887869601412702270098517026349260896053571326578623313543321698924879347936886831350504346678510520724403487391267823421105087029307274315682420602610071931403419432477888921831014265721664841223233919869025141417832407944529666698509800704245737819146599868325505600052591996287201672705478716537639642817178146012785595787805402628894921580343306807759954367135329020243949262732399462986693530322590363473401970155232754185001011891781327356527386298929629595753803891015954001184360294372608864574329999043490259579376540362064360172111537599796223966803792157930053620653688654818522403810025760716538446216125723632753292302387258010656808321921797359187540719029431856655098074034855932572063087541251596653880929682909188535452047361321194629280156806844777733429243719928897540155853627709207501048004424496023302318503648436701937832218436566419459382145243360767846223282581243718614710782306468558057335978022354787167217525476734636986948594381457923034806210510757665971533526601489272199698334435237270563693333655231048233735019189807458499219378627653249849993134717611203108444202711671321832421166333507051723321466373327346752759726887041684203729304414767518464519672828138307187373331737929558417626985997682923322480703857689744535289032216875916168321562962100111443114492196570471408082671978353983423248433508739257445245178371964051976503401969597820607679000347937744372402164316969408311339033455959430390271185286326028736990124347961599076659478594700147530931834054402391031569949534400940445563550174114528713077433273678619556802180958693820781763799866398867092800566930984913734290604373439200612898290736957982245603090600245911102906813896044887657023586127831940991433702582829602415289664767844109728134517672567601889281) (instOfNatNat (nat_lit 50965627606629614986185118156684339663754191406293387363550020255844003476501618093811234238284489357799164844880721746269564726480136187857392309430566758044736352040924885410879900764504419728271712267540754157641881533599820419957496501474293831130381229780527870272530921278348490697615413183903984180653398825999408098292983657701826285712793334401164348606326581670761063602211932876509857021199019242452933213818685958262637294818789518296459698346993979327581950723622840101402373485601635988637598414506676716383163239040355392459510254841532896481348598877752492151723388045268033750733587752469083910892022906951768009281717053649424747144480645283876731025958601340108421896647189358664259511766580911530481740989347153553854279125262628672146820964156592167076855149339249117017089291988785277650837152480761944571665222309542289546492832304223655282846371137888808950125925805120705091400863243893165173724880187253363927582500582345575602008939110753536042155893667336682860857337543565206453827364618137726742817515706794528746748544157476578036218675270418153782149061554355302667288162498912100815849963239246344453255814604976823856883210161416093090336972252519567778702546077441575930020749251412930841971508797673140155488241828405436824247060038925755600687848682987048152487325997500785077279713977108846712230204245342021511099230635814514034009605738096457130265806823594603666116698526893357538080876905865717296456367228631541299405925655931506096980411186071414629407329046581642707286280633017339350465027812811635505537617438386194218466181172041687063976383529382120418169518425654088237914179152331477955863555436822283028195057318789009142428101165950759288913310038096927903541460085081908464768000366398869120280433838946237767731184887869601412702270098517026349260896053571326578623313543321698924879347936886831350504346678510520724403487391267823421105087029307274315682420602610071931403419432477888921831014265721664841223233919869025141417832407944529666698509800704245737819146599868325505600052591996287201672705478716537639642817178146012785595787805402628894921580343306807759954367135329020243949262732399462986693530322590363473401970155232754185001011891781327356527386298929629595753803891015954001184360294372608864574329999043490259579376540362064360172111537599796223966803792157930053620653688654818522403810025760716538446216125723632753292302387258010656808321921797359187540719029431856655098074034855932572063087541251596653880929682909188535452047361321194629280156806844777733429243719928897540155853627709207501048004424496023302318503648436701937832218436566419459382145243360767846223282581243718614710782306468558057335978022354787167217525476734636986948594381457923034806210510757665971533526601489272199698334435237270563693333655231048233735019189807458499219378627653249849993134717611203108444202711671321832421166333507051723321466373327346752759726887041684203729304414767518464519672828138307187373331737929558417626985997682923322480703857689744535289032216875916168321562962100111443114492196570471408082671978353983423248433508739257445245178371964051976503401969597820607679000347937744372402164316969408311339033455959430390271185286326028736990124347961599076659478594700147530931834054402391031569949534400940445563550174114528713077433273678619556802180958693820781763799866398867092800566930984913734290604373439200612898290736957982245603090600245911102906813896044887657023586127831940991433702582829602415289664767844109728134517672567601889281)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece297_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece297_q852_oai
