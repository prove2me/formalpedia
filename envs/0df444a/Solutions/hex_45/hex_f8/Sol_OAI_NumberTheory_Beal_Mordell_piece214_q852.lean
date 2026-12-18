-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece214_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:23.976455+00:00
-- url     : https://prove2.me/submissions/6763e96a-d25e-4a74-9023-bcd13303c52d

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
private theorem piece214_q852_oai : Chunk 7551631420 7551887872 :=
  certify 0x38cfa759f572ab203584903d3851de27b2cc2cc7c920530c502913b65fae250cb01fdaf94136405a90fe479a0485f2cc197aa6c1d6d713408fc1c6008d05454a27e4813dc74656ce65411840b4d0286ce4b2dd12c30f2a1812c5e9ac49e746474db49023a46171d5d0eef6cd765812ab1434ffd0528c5f3490090444e991879a58fbe3813f13c3b9dcba30d6c0f2c0e1841260b9d19cf37e059d77999f77b927d33d240c84e6ffbbf0b47c74d248160f9cc63b49ae3285d1c03ec0b9712b42a28f02281a126ac8b73343ff99d1c0f57cd42923f57354786042b96222ba83ee928c3021f0088db203dd6af7e3816ba6d711bfd2fc089c50279735b05e6f3794b92381df3ea988decaf19f10c0c2b63da5557e60c508605a1d3bf18acd8688f409f48e85234d7b54b12280f355a7dfc991aa02c10264dccac1eaa33dc3a1819566f323797dc652f0c0e0f19a86666be677605291cf04f7f741e2e4302dcdd8aae8f9fc0042592781b3659b7c29da474ec0d94b16f5c0ef43e27e0671a52b3265c3d80f40d60f5557cf996acc1b796075bc1cb3f224953e21c700b70f547703fce1ec8205847d90bababca18f40b94bab987383c1f86081985e2e4e369011cec06747382dfebe64c8f3a9604d8828d33d16cd43afae1fe6ffd7e709b30d86e780c3f5300f692d51b803cfa2d9029d6b3836e3f9d5b7fb839656dd6e6964d8034d0244c472478247821a82058efbe573c5828d5d94703137873b2a1b91872051d82c5884410ad6f40a1f254f98d9802327e05f10999afb77ea1577e4b02fe102de11b69b07fc7a581304e31467f2ba4ebd02cc381089dd8a8d3f37a581d7491749e4fda593f3c902cca40df774e2c0888204f7cd423fd848964bf02e8c3a8f59f5255b81c7363a884b188cc0a8f942c78b2791076069b3c4035d0146d4f409f1e6863e4632b61886074fdbc9bf073dccdbf0256dd2c7f99d952f1218187060d392326eccab0c0adc6e774e9bee90d7e046186a48faa5c2f7eb140dc45b7d36a28583dc86061787d75fa533d2ee5140c6217f18f5c55375886066320557396d7d171430379c3d3b6d8ce140c8204f26135c5c9586d65dc701fba3d8b5de9bb88328a04a87e24665a95104bec701e6253edd656dd8ee66381cf23c030cbdecddbd0c0a5776380cf2e3ed7c98e065139b032fd721ff4d47024499b33fbc21dc7201a5e1b652804b1654f4701c089fb7b3f5999a35e381ab68d77b1269df6cfc072616f7a48ac648c258e04f38e15baf282a3863140d2d44f777eefa35d8a8e02b39ecdabf743403544702d9805ee9ffda36501238077e7ed2156a7a081d45031368c7d1fe546b5528a04d55d01e8c0b50cce047033245c86b5c8b573b0a3818e5849513944365ab74902b99ff50ca6f18add813c1e00a878756363645021b705091730e05d94292009c38248507a445df51402a241b4375718ee7e48e0668bacc7a490c1f0bed240cf691a5457d7ac17328e01b7b43b6d93104ac7d140e440686c895e87bdc1248078c050748be3466230c08efa83de7b3c2967d78e033fde415f3100dd76254b019957bbae300b298f6c92065f5d5879fee31b6317240785fd981b6e35132da28145a8b40d719801ca445036a92b0a97cb61195a1811e1240d523ed20159c502423e238462e5bd5ffa380c445eb43443e3fc9c872c0f4b9dcba277bf818fa2810a3272e59eefadc7cfc90184f8de8bebc693fe6fe581d1be305f66684a5f211c08d584dee9e9682dc996960427979919f81cff3fe79340801018002b7ffe87ffe6800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7551631420) (instOfNatNat (nat_lit 7551631420))) (@OfNat.ofNat Nat (nat_lit 7551887872) (instOfNatNat (nat_lit 7551887872))) (@OfNat.ofNat Nat (nat_lit 649873295008749224547380830958928943125749109343751591970381525726840121285356335346922481144198670567167111166145017471727071634432695937256219063873468794239595413112538206667796040812967402429706314992108076180305942681222543051447319776327351064443902015697037329640380154676195057625503679405192473094798658442140528795321728376517685751758777224014617947039284359896167635300064050236122425504637108222740824304707564454955442394710144877649477253169586445516682956905046950730724185529881055404504663505193152140105628809818966525153326537622599718579186200594579758551460541790741050215286231492570042555267313960661091663636259538504865375212122500492255171628279418751187832099863839442008968960666527692478305333220304186636054900172984719167199896852673982187288203993759985907183287879369713561280089490123786899925685528286003977193067031222845061333973640658310303447490354695361249655596907897796074179133408734626487872561083936488649269486370629628784130305566227030439587623136042549918783669672254994187046780236578399725026663881269339167925233757494785804857810332050101940033557301964088567074502193847293404239150701458942848367407095922436875902268296047762710298001347568750351314189512104185107556349237095681825342496644089113210843998734128624169219969156968181704986177102853178655403876306272186736267542315939043845951138025517252409515488093384449015826074460835421050817879185716817813789919128502372775874807634209933146581668399680390290953424772552992497515093421851580392298143160590896428984371667794882591688035645329871802642496108867161561839047774634078873418529020354132186845241015190060647881161522842009065544280896054957820308454219409208367930474014855749350204914299822473331270763805102896779880909849017725825061666794482797252128821830877220992346383198110602958039846300538736989831569063816585175876412606876258320929496854293814653028713798667327875972711610572422436217322539946592625614323194127509978491507886679654493710131974227277814893934940050940343974500943484209836203151805234423492712512658011351240701089674234414569817135543686374582641746784593301868452352877166169206989529315302904699731608945412871724362223038462559028331977488935528304606532210245384363937357923452749576992680795576998398011746944320872523248225178215479742390005246169783162906729005393966164025454865400396221651938961735444885185798938484155453639366066278540705997658049168650876031299733330324365542301963248097460778951871315713435523409700079689959884936388187205187409376600074574095762181601037741080707642060425573168242258474684289897460280668708142600959654103153369433456530709295825304774972664731054628118088123597769641930846405548485618976888174805158279253928414134922865635599020824302894520223648184484219424220498083917800954698596683760621629453029652542461283670525234846846062467902488201570122018615086306089952699056176229556145083006060090021006362512719887756437469613075893266306914698471473903135860417966986187758055934846919352643709382752465446194587468066178814633649680240235853760478987766466828540733627107390064894438211376401954111489) (instOfNatNat (nat_lit 649873295008749224547380830958928943125749109343751591970381525726840121285356335346922481144198670567167111166145017471727071634432695937256219063873468794239595413112538206667796040812967402429706314992108076180305942681222543051447319776327351064443902015697037329640380154676195057625503679405192473094798658442140528795321728376517685751758777224014617947039284359896167635300064050236122425504637108222740824304707564454955442394710144877649477253169586445516682956905046950730724185529881055404504663505193152140105628809818966525153326537622599718579186200594579758551460541790741050215286231492570042555267313960661091663636259538504865375212122500492255171628279418751187832099863839442008968960666527692478305333220304186636054900172984719167199896852673982187288203993759985907183287879369713561280089490123786899925685528286003977193067031222845061333973640658310303447490354695361249655596907897796074179133408734626487872561083936488649269486370629628784130305566227030439587623136042549918783669672254994187046780236578399725026663881269339167925233757494785804857810332050101940033557301964088567074502193847293404239150701458942848367407095922436875902268296047762710298001347568750351314189512104185107556349237095681825342496644089113210843998734128624169219969156968181704986177102853178655403876306272186736267542315939043845951138025517252409515488093384449015826074460835421050817879185716817813789919128502372775874807634209933146581668399680390290953424772552992497515093421851580392298143160590896428984371667794882591688035645329871802642496108867161561839047774634078873418529020354132186845241015190060647881161522842009065544280896054957820308454219409208367930474014855749350204914299822473331270763805102896779880909849017725825061666794482797252128821830877220992346383198110602958039846300538736989831569063816585175876412606876258320929496854293814653028713798667327875972711610572422436217322539946592625614323194127509978491507886679654493710131974227277814893934940050940343974500943484209836203151805234423492712512658011351240701089674234414569817135543686374582641746784593301868452352877166169206989529315302904699731608945412871724362223038462559028331977488935528304606532210245384363937357923452749576992680795576998398011746944320872523248225178215479742390005246169783162906729005393966164025454865400396221651938961735444885185798938484155453639366066278540705997658049168650876031299733330324365542301963248097460778951871315713435523409700079689959884936388187205187409376600074574095762181601037741080707642060425573168242258474684289897460280668708142600959654103153369433456530709295825304774972664731054628118088123597769641930846405548485618976888174805158279253928414134922865635599020824302894520223648184484219424220498083917800954698596683760621629453029652542461283670525234846846062467902488201570122018615086306089952699056176229556145083006060090021006362512719887756437469613075893266306914698471473903135860417966986187758055934846919352643709382752465446194587468066178814633649680240235853760478987766466828540733627107390064894438211376401954111489)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece214_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece214_q852_oai
