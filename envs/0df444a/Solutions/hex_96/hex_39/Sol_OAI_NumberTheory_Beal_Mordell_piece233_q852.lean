-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece233_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:45.758942+00:00
-- url     : https://prove2.me/submissions/2b6ac852-0a85-444f-829a-3e970c993763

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
private theorem piece233_q852_oai : Chunk 7562601628 7563183048 :=
  certify 0x73353cb93b1c523fe82059b8f5966e2ba4981040aeddff59cc99dbaa20802cb79c89cfc6215bd0086cda3d161cc8e9d815397403706f74d12fc06c91d2ddbedc96595364802e0c32738f0a3adc0cc0608e8849ad94e6a6481d066fbf2044ddbabd02c89fcad40175ead7a07221b1721ecadfdbb0205dd43b3a07c5980be2cfa6dc99c2732bede0776c00a79fdd9fa6e1d1c7f8d067bf2482c8e9f545014e535c45fdec4691b04156b810b51cd1b9b72e0b8fb254864abcc4a71f12180bd683b5430b41f1dde61c3b6c063b9e48ab3fdcb6df984f08da4d19b38711b2405d270ddefb1057e9ee9a6817ddef1b83ae980dbcc86766865f070f5a2239602810a3c8b4d5cdfab960b4d70167b69cc12042769ebeeaee535f10c7c8b7acb016aa8048468ec527cff658042ff22fa29c1ccb908c1823b1c3321d6e6280955c5ad562e52c66d71114c0c52a795b995de65d6ce5af83344ea77599140493a14150683326221e79f5b607935f20494db7bebafd242dc0ae9fcd46c003a6a98086afa3aa4cb0bb72cc724b08c9d61331ec668151d6e14aa7a77cdc9c5015ccc21d46772e4c5b95b99b20626d802f7eac8a1baf95a9c4dbb8664b2a4991e7813621cda656db30d7822da4e6afefdcd5ef920634a9663e7f78013f0404ddea1018db686982e889e05e788ea8752ab339351799d9ec912867628197f069f96126d18bd0133f2e0ac8dc07de98949a02be585f052a6ce730c7c500c2313c978a9a019a222245151af4bb0130e376aa97dba527c533aaa05206a9d9e3cc92d3a51c8dd29d1ccb9a720819aacf94c48acce0d9749f0e8aa8050df9e07e0f75a8a880fd0a3f03f07bad454407e851f8179fb51a5db19241ddf8d3e47df376fada7ad0a1bb7156831a39aebbd3d403edf351036791fd18abfa361d7b8b85bcf418283231822efd5bdd9d72b9159cd4bc5ae7d4831a39aebbd3d403edf35103fa697696f5d56d871f98b64cddb826ea52e8537d86357b06fd5b12ab79642c90625ed8b140fe9a5da5bd7557e857c5a73b9f67ef43168537d86357b06fd5b1298ac5089985b2231b140dcdf0ef24d2517a97b851f10e48befc0dbc0d0e0eca74680a8001becd6f76900548d0d22e57d67db4fe7603c585baa5d10a21a5b20148379d9976415b6f6dd6e755f8a31db28b8467d2c09fc9d100185ca5394d31bf9257f9111a3eae581e1e7cf77824c36d20176270083ef0e18174afe003e00ccab1c5e21b96e5a32800fbeb3032511ee64f723a717cfdffb729b4e95e115b01959787ff83708c71f625ae441656929f8ee5cb9cee28de4647a8becf19f1e23669d6f2b1f111403a81cc11a7d45bd5c333bee4a3da5a6c503277eb11bbb331f7206234c4ee0ddf2d6c44d34fad42f424489255ab4448f2d03129766953141573c0e561ba199a4d993d4b1c3db4cffcca1140ba8321d188dee975e815f5a6257961f85f82774d8eae0eab889fedb93e3299188aa18bce3f1f267240cc464e47e88965f1868081abf9a1cbe14833c0b65b81613d8a508f6e28108a0e3da68bb353bd02b7a12f2290e21b724bf876bde44b177369414f4a966090b50208941c88601b788555faa0556ae7ece1a08c3db16f9ec0a4ba93bb1871828e1a940f91dc71233b1a94aa8d0938b6ad8e020ba79bdd51aac20017dffffd7b5c19a61b08d9f5c6a5812186d07be2bf86af600cd016f12b5ce0c2fca1a2a09a02e159d91b98a6be2d24d3409a4e160e2e917a412c49603c799b0abdd825db2d47032d2b6ac4d538b37f43e580d0ee7932aceaa1c09312c0d5e0ae6e2f193e52d589601ff503c8cc9cb1dbb9ccb02d9e68d5d5c898491b02580bb5b5a733af9e1e4c7c903c4a8c6204c554bc542381600206c3fd364c06051c0c205e92cf7280840d48e050b6c3a5fe17f6afffd2406ed028c264d35e42f564804b5fefc2f1bd0288d149025d97895618477913af65818f541ff6b8b36df5a71c0cea253dfda6070e1672480a7a44f597d6313ed34503324136780fd3142d11920604c5b0384cde7a48d9240d01b5baf948e854ad88e064f1fa0393eb10273f026ab7a008e8f22796c63810dc3f45d63e47a0ec03eebe8d7b162b8f266280ca69fe36eb660bad3c50162f1567749d1ad33820476afed4dc641244bf033bdbd00be9bf792ae8a05e4e528db72062b0f407469ff8dee2e54867e0631d564b18b88ac0e9140f8499b3d49f7341a6e281c76aacc9e222f3501bddae5c8de7daf31f8a0359cce1ae4d2a35473c703197669bdbf34be4d38a05ad81a8cd5206f463f0074d8efecd08a68f9f809b2ce0dd20f919f94c500cb30b3df2d58c7e62181c32ca03acecd0c60d0c0800c3800757fffb7fff8800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7562601628) (instOfNatNat (nat_lit 7562601628))) (@OfNat.ofNat Nat (nat_lit 7563183048) (instOfNatNat (nat_lit 7563183048))) (@OfNat.ofNat Nat (nat_lit 11189832746978865891398558730044752653525906088580964942559720293840063716774946916277366791369580326419572475695115520515517912026621796173462592562319185009100902384891399492044789937625244048818833399184581547028997585052341189033868630663583314545651424138145378356059992940832829515169143960348195960016987123195948774847245402345538052540147880184084854647370966523901586622229668011636964422338728712375046501705053282177302157079948534619407952196261768221990676223856370329224494543215190587210922155622151779966382467016907175857252243598019385224284480597195026549597462885677035500485608050587667149898146821519993369915076330133849896309731189957621398249207690608336111209162318253686096353802870123849117063802503928898050360041405831793284986100417277568064605011992533271493126109237332120174176176931794008174176198219455607109462030528189478056429821947487856706293873575859828842012459505594068795315624270497779957404921993299458408868635628152572074874101055363559145968704693211251624933197432448285671649384181214514980402462946836988475645711400222025186206999249570748995589161839946433577232004001994226326623466033927156099820488030923127500746865028220076868281411031685085405329957991584175586771899436182684326864413737308709826756727671548677942103839816238468135988142728832081132838473183874852316318933597765575874793813518465170705954727044174378148833705841668079741930582499830555531643221003063778248580451929475696622930401219679373399630419918452152876607367887748493234722295349580330701895443969906120185621096491173132320153727051387887826297895379231579544383073329432744800051396812246080402179356908663098414511566743573248347086203200451085834686089195479148792795282526436052663028825509067706616509444491302263975785778950119554785579549900989981238274963252467436211065773717594178206491512560781512791576087476646911125508154783967638331619951152938539721597992115620155380736700754748946912630727528367686075671139919447839512645381206056517535809275082572989702253325789247743934053383388799263943245192434745192092080894070725803223825358524280734885511614170800272818152180198458684449190306551709049377441610724440086998422833313926250485581549540379569773875220326708340016183885639409932078523253320736540878637997532786680359148125167147631219820264403309731486572730133169572360401211093491885200946166381620330540291898649295693879848395656814850125054984412087228099485163068725057576089741495202539009430888991200173345236224196508376726575943337641875653004818610637431455802652836953698415774501364472317916442854598385374074397920288555485087775873570490712274210793955803860698602226508753075146483247894338515602763483774388461052097157246437002880562955115956676027744438618252668662189446512560438300683158259994241958231423335274276228381871310767192666479875947354038569380840382658680091406655161132373502477302031690394445098423541590932118826820009898508881376456870227208538005347421751898996064360100772147804395895263610577126380059290213696546856742562998068218197540366691618758138856031860311745561781169388281801368416217346260848102415847783629349853534314536749471178966236216593857244252985128755251565860752395077740199847891355339629502883168579244528224041704565797419082361829701977205548243380575083477699513650514468155551855841611337523289139062430176977746664710102203068033934465076443847308464454487584542174459438055821044283671211366633047329244922154268775317381927213307397674481214284276665021773757301073697079307329464992795390589364400118757068964585319579098233369008732811911672367160376114571527141667919626869996803557345657094080092319486540407258654486961751957048792919893070565355236005388398985561631366369185214332620694800364415158476197750538393845479871572175075752300846022717809731971294973661928134843355300162147814648583330650748622578346176722909720160995131021720339303507457200786822941277099681292609258979160052937820774442496616102505897680441123047142073339423360677675297105678718083380096060697877969155437279954730791772560956227921689227676073208687606890497) (instOfNatNat (nat_lit 11189832746978865891398558730044752653525906088580964942559720293840063716774946916277366791369580326419572475695115520515517912026621796173462592562319185009100902384891399492044789937625244048818833399184581547028997585052341189033868630663583314545651424138145378356059992940832829515169143960348195960016987123195948774847245402345538052540147880184084854647370966523901586622229668011636964422338728712375046501705053282177302157079948534619407952196261768221990676223856370329224494543215190587210922155622151779966382467016907175857252243598019385224284480597195026549597462885677035500485608050587667149898146821519993369915076330133849896309731189957621398249207690608336111209162318253686096353802870123849117063802503928898050360041405831793284986100417277568064605011992533271493126109237332120174176176931794008174176198219455607109462030528189478056429821947487856706293873575859828842012459505594068795315624270497779957404921993299458408868635628152572074874101055363559145968704693211251624933197432448285671649384181214514980402462946836988475645711400222025186206999249570748995589161839946433577232004001994226326623466033927156099820488030923127500746865028220076868281411031685085405329957991584175586771899436182684326864413737308709826756727671548677942103839816238468135988142728832081132838473183874852316318933597765575874793813518465170705954727044174378148833705841668079741930582499830555531643221003063778248580451929475696622930401219679373399630419918452152876607367887748493234722295349580330701895443969906120185621096491173132320153727051387887826297895379231579544383073329432744800051396812246080402179356908663098414511566743573248347086203200451085834686089195479148792795282526436052663028825509067706616509444491302263975785778950119554785579549900989981238274963252467436211065773717594178206491512560781512791576087476646911125508154783967638331619951152938539721597992115620155380736700754748946912630727528367686075671139919447839512645381206056517535809275082572989702253325789247743934053383388799263943245192434745192092080894070725803223825358524280734885511614170800272818152180198458684449190306551709049377441610724440086998422833313926250485581549540379569773875220326708340016183885639409932078523253320736540878637997532786680359148125167147631219820264403309731486572730133169572360401211093491885200946166381620330540291898649295693879848395656814850125054984412087228099485163068725057576089741495202539009430888991200173345236224196508376726575943337641875653004818610637431455802652836953698415774501364472317916442854598385374074397920288555485087775873570490712274210793955803860698602226508753075146483247894338515602763483774388461052097157246437002880562955115956676027744438618252668662189446512560438300683158259994241958231423335274276228381871310767192666479875947354038569380840382658680091406655161132373502477302031690394445098423541590932118826820009898508881376456870227208538005347421751898996064360100772147804395895263610577126380059290213696546856742562998068218197540366691618758138856031860311745561781169388281801368416217346260848102415847783629349853534314536749471178966236216593857244252985128755251565860752395077740199847891355339629502883168579244528224041704565797419082361829701977205548243380575083477699513650514468155551855841611337523289139062430176977746664710102203068033934465076443847308464454487584542174459438055821044283671211366633047329244922154268775317381927213307397674481214284276665021773757301073697079307329464992795390589364400118757068964585319579098233369008732811911672367160376114571527141667919626869996803557345657094080092319486540407258654486961751957048792919893070565355236005388398985561631366369185214332620694800364415158476197750538393845479871572175075752300846022717809731971294973661928134843355300162147814648583330650748622578346176722909720160995131021720339303507457200786822941277099681292609258979160052937820774442496616102505897680441123047142073339423360677675297105678718083380096060697877969155437279954730791772560956227921689227676073208687606890497)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece233_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece233_q852_oai
