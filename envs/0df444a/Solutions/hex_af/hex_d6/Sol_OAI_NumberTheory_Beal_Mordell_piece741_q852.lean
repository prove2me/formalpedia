-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece741_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:50:47.837763+00:00
-- url     : https://prove2.me/submissions/5779d2e8-56eb-4dd7-af00-c57b1f3309f7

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
private theorem piece741_q852_oai : Chunk 46529670996 46569227464 :=
  certify 0x138bfb2596d4b986b7e0173313ed6da4d454a4300407662e42d517c3b61818a80ba16a4cca759f0c0193a4150e59dfe5c9860322fd2c3a57c646cf401dec6713723125cf4c526803b3aa9acd5bf651dc10213b2a84c335879d7a01da31154667fe48fbabcb009a00ff83957a4c2da638025c13185b4a5c9a3d00867254655ef30c79a1806abba611652fcf287350fd5c070652ff0da038da7fcc833e8fbc97a6404100c0192cf228984a0c567b706d806e5b8ff3792d9db8fe00082000220009e0001812009156104a11b0ba25802780a843f4293fe61632c0b98117a5ef60d260a081fd29ef1ca1b0a4dd351c07a4e2005747afcc078e481b4ee196c57674763d01852985e6294b8aa2ce380c3850e15139417605f1c0661d236e7aad4ef678607ddaca5b5833969af4092c9b5abfef39e667e0674d777b0b028724bf007def615620ff24d082f9a00e869862b542e75bb0203b615a74a20a497a0092a39136b859efef40494939b1e10176b37e00c0ebd4daad2fe206430009d20adca739eaf0c8c9d6b81c367c4ad2d7acfa000920000e0008a00004c5bc7c83f8839a37949202f4192ab56a0456c5cb240829ca1affdb6f8879a28047f999b2fdf1ba83031c0127b96eadaf61f6d658e06aff5af6eab3414c643036e3a0efa52a08f91e1807ce6bbc6110fab28f0c0a49df5a3903f6db76076da6ae81d9411bef4016a08a34f2f02e165860167ca25c26f57f333c1a653006c1de09b6d0361f3057eacc3839ceafec3020007dffffa00075ffff3264a02c19ad0e0e7e1807c1f7ba4e18e671197ccd01ca8373da895400b20fe5805353f01113d2097bd008ea45daf2b556ed9309203a423f125c04653d531403f2b9e4540ff4c55dfe4813eca3bb1e09b8c198c500753f027c1add35dfb8a0090dec85a7d5f1973f014334271eb1d08387a00d2fad92b60283f697e4b003d3d96418b8cab7205b1b1eb0b7404bfdcfb240e264e6b705fa24077e0098f7e66a4221c8bb020006dfffe600065fffde05f0fab8f20a6c367692035edfc40cfaee59b6fc702c89093fab2fe83915638049b47ae8136887ea84490307191c37e75fe6e738a00a0e0b654751cbac10405a55f37ab6d1eb797e057915005ac912aa170401d1be0b4e515b767604000bbfffa4000b3fff970e4c39d3fa7e35bf5140314d4c47a29dd4dda0818d073ad58d122adb7f1c02d86bb283cfec5dd468e06bee53a3ec0dd960927240d617dc822d29c0e1e806476b9f689063c20ec5030aab7ce2037231b81cb490a710a9b0e87f0c0800147ffef800138000f8000a7fffd8000b800098000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 46529670996) (instOfNatNat (nat_lit 46529670996))) (@OfNat.ofNat Nat (nat_lit 46569227464) (instOfNatNat (nat_lit 46569227464))) (@OfNat.ofNat Nat (nat_lit 82209641432498854857575185973268103686711887021945085961270309616114998716223545894970189720319581097720220828926002543170916380585315195917918533843449497418856787675565317961438529994601913420600951075147512531878903304280054181376454246532613616085063174622868497508209793548649070543238203401684298433188186982972880027887057049328121014497326717833662220756706876835925949137809279082971334799597161294516044298894325383110946370859873479419730185073830442011058151177815443792357644321848642310099518116766344059251751841031848981063949585268254063728110560338532170694451453892067788372671345413368130744243610962958495289284381811289223373875577081248804721974113899357496827395303423682409135621060328869924177985107425137892003220641059248074615774887890486116093235577981879303450781127503134172345585852789480676303938612240720360434366430522430653289183706504432520427648954628634472743334447036773707136321011889856137030765007518972724247845027469258500775692023049457895042875991923074198302235767491639510911330838962615475762471803890207062711362048792985172014212201632028907259198442213876410859791900395992396157927038050570930322303993757294442867498472904296533622339298898255839003929731380383852695218169191702093012567161928730108263842220169846535767272722350813137443173870711385684488361057581642186924550855889565916269687385830821280469859222472240433056306024749259631338651507842208379144570674497324374081958548377130753064755169602466361581677295348734009894954145562007946956941688054374523752872211628253826454271583773737925812747107929041798856141735625563273757818190676911172607698751523624755374674857036267713000508930511222147027470274323342726583026034814068683035457544417650898623754863356653649632554157135089272634927579449366506213804811343622477323118658070120769957738058120464622573662203114089079276620181547839962161474747834686580118932147928029019989964711559659601814640528922869664800771590919267722420994478629866189726823942947132563708700475104401008109362978116200338919252939602387309127192436921687310905659744137768942555939946385789481396752868018731885763961551834721373184279380484933247314983916540293369127321457044012468956027288912535543495014878107774841107630842947266728007504849756552768012250309767205546885131) (instOfNatNat (nat_lit 82209641432498854857575185973268103686711887021945085961270309616114998716223545894970189720319581097720220828926002543170916380585315195917918533843449497418856787675565317961438529994601913420600951075147512531878903304280054181376454246532613616085063174622868497508209793548649070543238203401684298433188186982972880027887057049328121014497326717833662220756706876835925949137809279082971334799597161294516044298894325383110946370859873479419730185073830442011058151177815443792357644321848642310099518116766344059251751841031848981063949585268254063728110560338532170694451453892067788372671345413368130744243610962958495289284381811289223373875577081248804721974113899357496827395303423682409135621060328869924177985107425137892003220641059248074615774887890486116093235577981879303450781127503134172345585852789480676303938612240720360434366430522430653289183706504432520427648954628634472743334447036773707136321011889856137030765007518972724247845027469258500775692023049457895042875991923074198302235767491639510911330838962615475762471803890207062711362048792985172014212201632028907259198442213876410859791900395992396157927038050570930322303993757294442867498472904296533622339298898255839003929731380383852695218169191702093012567161928730108263842220169846535767272722350813137443173870711385684488361057581642186924550855889565916269687385830821280469859222472240433056306024749259631338651507842208379144570674497324374081958548377130753064755169602466361581677295348734009894954145562007946956941688054374523752872211628253826454271583773737925812747107929041798856141735625563273757818190676911172607698751523624755374674857036267713000508930511222147027470274323342726583026034814068683035457544417650898623754863356653649632554157135089272634927579449366506213804811343622477323118658070120769957738058120464622573662203114089079276620181547839962161474747834686580118932147928029019989964711559659601814640528922869664800771590919267722420994478629866189726823942947132563708700475104401008109362978116200338919252939602387309127192436921687310905659744137768942555939946385789481396752868018731885763961551834721373184279380484933247314983916540293369127321457044012468956027288912535543495014878107774841107630842947266728007504849756552768012250309767205546885131)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece741_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece741_q852_oai
