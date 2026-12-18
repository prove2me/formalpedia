-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece124_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:59:25.729481+00:00
-- url     : https://prove2.me/submissions/89a5f9cc-35b9-46af-8b6e-f8451475948e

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
private theorem piece124_q852_oai : Chunk 3806889828 3807163528 :=
  certify 0x2c822ea6ec9145e8690c086a3a12fd6faa8dc81235a317c47700a653b1b3c09ee17768747a881088604c9a4e5f8387806c06e1340c621d40f76cd7b35e80e6ff594fcdc6e3ddb86af4c09c1d628eac7e616dcceb7a2e204aa1ce7e50334094e89e63e2eb4b3d68604ff96620540f292a5bbde2b6537c6387d997821fcf6245adae4472e30a3671b9361ed45502c7598e0e872d77f421304046cb7ef685df1d102d3cfefcefb404d6fb8a0360ff878d2b54b303a329f5c9c2ee38ee61815b86529eb9d394ef6f1c0a862df59e133a0f5e812ccad2c83475c6172c5028a5c2487d6558404f299a0552f3ab18079a154f4097178e46e38335d166fc9e0476b774dd21bc190f40dd16855277a38c12d359602b0c1dba572d0d3612f240cba2b02cbc371a3f7e079f5e6c36737abaaf4085bdf884ef9fb275f8600fadc3da08faf740f040972b5780d46eb349e081d3e242755ea59a19c10318dae925f052af84c8a04e864f89c5aded68d1c702581bd086f301ac8371920449439847f73ff34b04701f6ccb3326b23432ffa3819397f94c990db500db1c09df7918bc6e036487a648113e1b4bd3e192ebec3c901d0bc3a13b9cb47d6820499bcc2ac65cf9518dd2406c8407382e13c2d70ae4816c27afae4d67c5420ac902644fee347aaf9c3b46381066ae3d01c39fe79f94903414a2f8df6c9161c209204612472bc5c3ecbc715cb007f8c19fa39c6574806381557ac72ab6387bd37a32c08726dbd8df57034c6659604a7672bc77eefb5c40dcb03555a44dac69bcd902f9203f39a63eaf9539f03c393408cfdf7b36eef02f93029606f1d751f0cafdb3a88f24083f5fca9d907bb82da1e6812b9f91faaa2aa18fc2c900e8184acfd92a7ab22d9204d3c418189e9623e353cb01bfbdcb130831bf7a406580baf66d650ff58b1450c901045009d0a8c6fa5932e58008c66f342f98b39f311c08e86c920637d85109502681384e3708972a159b3ef2c0710cf1fcc745eb0a4446680a39580461410cf96771c0ffce85292c04f514a324818cbc2f418c0c0c3355f2c07a164e5a1fa48c081fc960400bf3ffffc5cd46ffecd6a320923b4f0225030eb10ed73efd5889a02590a7c98d0888a3bf4701d24acac4bc2fe4e3729204ada105617226ecf6ab4b023604d140b5f6333dd29204b1b530ddf259e0d3f0099993e076b05341d8205892e2d35d83851a2914092cd3dacc054c9f7a081b2ebf35a58348d54fc08021d801ad7ffe17ffde800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3806889828) (instOfNatNat (nat_lit 3806889828))) (@OfNat.ofNat Nat (nat_lit 3807163528) (instOfNatNat (nat_lit 3807163528))) (@OfNat.ofNat Nat (nat_lit 83577953676236457846335152906978570968597340179432858317043492402482695361979912043862716428225901856967364877667391754687540043671714409325599698520794122054234236605609754471784023528715484678173227104112546312512011092104830482381732045666899102286889531195960582298144440910680045050890296853906767975467986754002803098152701699391192816415062243278773189409742983919040401737179861930837259182528508909453217917928809092466509512832178418908744850708484108304900505938313392125946068298670932050526338926552464749996709053944009470201599677815059158791961851527417237984672517816441845297179734597251732000716334092421493620188407712846145619013389691497571871078139266346311267082658935612589274357502434776819097323560512964043431191394922772218171803984038196399729264078160111802389444275464655428373971933075462621035660414143345710439630167525551174601235720583401237186854692684437402840678639159337978211009852902679434725492232898022945142971531929264675330154381323347437289137829912458066294815130923897424385300333938943724564221896435250596512137077259818859800693567403953847857933783491639121105645451243376825784002688815787866903934943666609525263346031075572463372188830560370535315788266144112492575737026301681063340923221512220551200386155974190808461863782043455741533492578460065318986233526474427924120639805302765255048982878270418734279728254113369635976798229676916979665220527384687143581570213230852256216580604532813965764598715874156305807131120295056158327501401516997387496947166822343980235326212262947790144134488417597943756852536686730888756189287393134625038414471755831909356368103794868819612757640856228110472227462153610051296714428269484646722589386043104011566182853630052730340048566130345220041976374101344715948997701543891067040881435005473993720976414403997207362651900280171233610885081488304576437848942908339520385958852057474467844028363651312035138359123324002086046359524896610762240067453077868385564895331810208425418890735037846007420149117478886318225132902931797790489569289983429406478317836529288455238228733233332519344150810873240665599836620234389019083220776732113046465699155824902919044949407357131125408125157376) (instOfNatNat (nat_lit 83577953676236457846335152906978570968597340179432858317043492402482695361979912043862716428225901856967364877667391754687540043671714409325599698520794122054234236605609754471784023528715484678173227104112546312512011092104830482381732045666899102286889531195960582298144440910680045050890296853906767975467986754002803098152701699391192816415062243278773189409742983919040401737179861930837259182528508909453217917928809092466509512832178418908744850708484108304900505938313392125946068298670932050526338926552464749996709053944009470201599677815059158791961851527417237984672517816441845297179734597251732000716334092421493620188407712846145619013389691497571871078139266346311267082658935612589274357502434776819097323560512964043431191394922772218171803984038196399729264078160111802389444275464655428373971933075462621035660414143345710439630167525551174601235720583401237186854692684437402840678639159337978211009852902679434725492232898022945142971531929264675330154381323347437289137829912458066294815130923897424385300333938943724564221896435250596512137077259818859800693567403953847857933783491639121105645451243376825784002688815787866903934943666609525263346031075572463372188830560370535315788266144112492575737026301681063340923221512220551200386155974190808461863782043455741533492578460065318986233526474427924120639805302765255048982878270418734279728254113369635976798229676916979665220527384687143581570213230852256216580604532813965764598715874156305807131120295056158327501401516997387496947166822343980235326212262947790144134488417597943756852536686730888756189287393134625038414471755831909356368103794868819612757640856228110472227462153610051296714428269484646722589386043104011566182853630052730340048566130345220041976374101344715948997701543891067040881435005473993720976414403997207362651900280171233610885081488304576437848942908339520385958852057474467844028363651312035138359123324002086046359524896610762240067453077868385564895331810208425418890735037846007420149117478886318225132902931797790489569289983429406478317836529288455238228733233332519344150810873240665599836620234389019083220776732113046465699155824902919044949407357131125408125157376)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece124_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece124_q852_oai
