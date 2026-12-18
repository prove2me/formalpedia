-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece90_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:56:12.58694+00:00
-- url     : https://prove2.me/submissions/661c6edf-4bf5-47dd-b363-9628cb88bb25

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
private theorem piece90_q852_oai : Chunk 1800428609 1805196837 :=
  certify 0xc000640000080430e8114aac16bf03020431da504a4b5aaf971c702ff7edb7b611db1c6ba381fc613676ac5b85fa631c0327c0aca594dd16793648009d84fb021ea138cd1c9006f4a36800ac51b881d9200bf1cf7169556dd30532400a9b813e83be27e940e48080c0c060603020007dffffe00075ffff47c92d00006bbda17a06b54a200149a8eb1f0401251c5f004486f8f0d8e060400681fbe95ef6c6bdb8601a37bd00007f0258c01cb03829a1df3655b78056492060301018080c0c08075c775b10104e3cfa9f2c0c08100038ffff700034ffff452ad7800a9137ec7c1007c92d003001e85f7a00928e2f801493a08f9c7030207cbf020b604ba2dc04300d1bde80000c0f599ff65803eb2f10658b8247a7fc9014180a0c0506060403ae3bad88091ff2cc919606040800197fff8800177fff7100861d04d6246037e06040402049213c4567df9b8e03ce25afb64e78549bbc700073d9312f84332c39a38064f81594b23c9c8434490013b09f604b8e53eb5b9200de946d0003812587c724017e39ee2d0960762df6481eac8fd83002607e669c9014180a0c050604000b3fffb4000abfffa163144c884b76c8a37c700c6044db8069976d1fe38075c775b100609e1a2d72c0e1a800000082df18cf6481e34c1bb5e87a01f4b0c0d0794633006116e1398e0705343be6c8a432e08b240ddbe7817e0d690ac89e480d6c0ac7071e10be1ed1c0118d70a5de61fe8960818100db84ba8000fd26ce119204000a3fff9c0009bfff9e0405f2c80013ac566fde801202a000071eb609871c02ce8a400046cce4945648028eb4a321e16ccb0dc5009d1f94ea9976b1234e3818fb844b731b4b262f0c9039a100000b114cf6ce1804e52fbde98c493fd6912c03eb6806c253520a77429601846f19b3e6ba564d704b000249e47465b4db4610920400093fff9400093fff8e0400092791d190a630d42648181009ca5f7bd30499b2afe2581cd0800004002e3ffc1031f70896e6a200e99799200a549426ac74d68183140ccabbea44117e626e86013a3f29d570533bd65140d3526133ac1b60e249c960698bae000083e7d36ab240c081810200045fffc600045fffc050000000256db38738a060400a9b813e81bc685c466481d038c23a7080d0a91b1c0e42d72600be73229be281f7211fd204436587431c001cf64c4b156761ecc648181030207efb48fb42c58b3af40800107fff0800107fffe80012800008000e8000c800017ffff (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 1800428609) (instOfNatNat (nat_lit 1800428609))) (@OfNat.ofNat Nat (nat_lit 1805196837) (instOfNatNat (nat_lit 1805196837))) (@OfNat.ofNat Nat (nat_lit 4771704571442486396261755425604926669279966771311695894877214079956861002297639641439716497645458590882373197710387594710354858924590376991893941055202131403802413440112306626063241155844769508634021792213267912804734961104543105320751253878914406322429022726439763557063612275540965835376998088391350650678947682258139597984916264673141259325068903424189068150587848823900735343399081070630122966614202926237515348840570397981937908466890089792278808856434472605839429996695154920016447112782783791316809555647041338667394586166379771529399031716097830689747144047152769093330780774188797658599845980594270642058481352060681831127976341866493106271301684668572423956004212663752923189778288482278333110422903409672569424156240810913559351487813882008099992795645517939807242881886498615484145914422268657819507921723546484796529454293480382362404038444047893555080182449821894749977743214340621474311649608248831371170506487812368022171209099900444186213735286575995874060808541131605430410396550944657599463655931547541575423526907829084565515698210681764227920636667786576901925838868246172978896320314210322705969420197883811446614745126944613800010030906490249141475128423658994424621103570343774763098922931196961348493461782436868603306706606417820010203078392694369889274533206178758124357592053028833007732915469845156120613451428536340451957389643823851420278749669337435525271596446950668396112444277824950387285852941766988214590345234709421266939427916582462465157495683200480446861475241068278340685677791792199439251846434242085472680228938058881353272579246653502947480586091117077237138022647577558477254052128739851706423932065220412141232458255110287608465142118765360661302886063681632624366989392511946620844829828904025566169899873179730239805368048637686948169855842277016132031835524421678417887835214533148188694479963888154644890574239645384826004983795200488643230002841396313486925201854252104593338227126251635848037453954061398259895665836209670868077184480800506423729783301081278164372135094775645837166345938703560013013949848337854438410804948601002245850825633010196998613487842254144260958529656950506298718362273361153972764671) (instOfNatNat (nat_lit 4771704571442486396261755425604926669279966771311695894877214079956861002297639641439716497645458590882373197710387594710354858924590376991893941055202131403802413440112306626063241155844769508634021792213267912804734961104543105320751253878914406322429022726439763557063612275540965835376998088391350650678947682258139597984916264673141259325068903424189068150587848823900735343399081070630122966614202926237515348840570397981937908466890089792278808856434472605839429996695154920016447112782783791316809555647041338667394586166379771529399031716097830689747144047152769093330780774188797658599845980594270642058481352060681831127976341866493106271301684668572423956004212663752923189778288482278333110422903409672569424156240810913559351487813882008099992795645517939807242881886498615484145914422268657819507921723546484796529454293480382362404038444047893555080182449821894749977743214340621474311649608248831371170506487812368022171209099900444186213735286575995874060808541131605430410396550944657599463655931547541575423526907829084565515698210681764227920636667786576901925838868246172978896320314210322705969420197883811446614745126944613800010030906490249141475128423658994424621103570343774763098922931196961348493461782436868603306706606417820010203078392694369889274533206178758124357592053028833007732915469845156120613451428536340451957389643823851420278749669337435525271596446950668396112444277824950387285852941766988214590345234709421266939427916582462465157495683200480446861475241068278340685677791792199439251846434242085472680228938058881353272579246653502947480586091117077237138022647577558477254052128739851706423932065220412141232458255110287608465142118765360661302886063681632624366989392511946620844829828904025566169899873179730239805368048637686948169855842277016132031835524421678417887835214533148188694479963888154644890574239645384826004983795200488643230002841396313486925201854252104593338227126251635848037453954061398259895665836209670868077184480800506423729783301081278164372135094775645837166345938703560013013949848337854438410804948601002245850825633010196998613487842254144260958529656950506298718362273361153972764671)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece90_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece90_q852_oai
