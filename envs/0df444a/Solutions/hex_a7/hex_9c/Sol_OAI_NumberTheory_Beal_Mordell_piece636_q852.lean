-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece636_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:08.722296+00:00
-- url     : https://prove2.me/submissions/b2215ec8-805e-4855-960f-43111f987cad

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
private theorem piece636_q852_oai : Chunk 34393059756 34414660808 :=
  certify 0x11625f2c24b6f0f6d31ca6806cfe0ef65d891e13d00b085e2d8e214cbbf27920016aedba07fd6a09bf00e02dd498ea1e867bca92033ed0cfdea897a2d50402e76bddce1ee8b874b6baaa807caacbb002520138f8c543f51e9704a17685a581273e3b09d51cbb28000c7ffffe845a6546eeb9c66bf6480d78b0e3872e089a7e91c044135569f230f75986280b627b947c8152eac10c031d07e7f8a1b92c9a08105da1ab3da790ff7edc9001c1058599a6dbaf118a01ed85933102dc62b1d01df3640315906dc1aec04775f1a839d76099bd6eb724700b22636102fff9057e1805edc695aead05b64b0c0c78a53a3cf9b056e01da7ed1ce5eeb9ae4053efd872431774d7600f232bc01b9be66b82173403616721c694d67255fae7fdfe1e764b33ecd00bb888525bb28596a5d849fa1d7819a5812c25103cb8fd4f222d56d00054ffffcd156c3fcbe18beb94154d01be7ac7909b88933b1ea5819228973f36b2d7387b490342838a58ef86490dfe38070b00907f07d0b630c49032d51695f25e255211e9207e7d8043b3cb93338d14063241bd1e22e85e968603e4d8fa7ff0dee05b040cb20362af5f279a819d6a239fbe0dc739026d1fd219fda16f9d805f89a32e5ec30d98c100f4a6a800e7e1b894263801dd534a2f59076dc05164a332702e4f8eca2806f9331938c8028ccbcc9033b144aa50b423d04a1814bef3d9eb2fdb861a51c08f8c7f0eefbac5e76013ca424623345cff6754b01e5cdb71da94e61cc0014bfffe990ece486e247a0ef40d95c350e30043841e679601927db6e51dbb4c7b0408e7871177b8e4155286065e68ee2c8beb7a0b040e5708ca4728c6781b08e004e79e31b5c4fc63397240a419efea827fcb097e0176abf3f24f30c87f4562d303418f52d6c68761cc0013bfffd8afb2b168e533c934f12407b0ffde9353e686c1a2811a5ad2c1689039864c50286693dee2843e6e9f80b0752aa0e60bebdbdc50095e6810fc395ba7738a072c0f50c91043a813f03cef1cfd0a2ba10aee8a055401698e3f65c9ef04024b218164bb13479e80051f9eb62ccf792a0b14d00e9ff1a6ee6c7e0e86c9201c53bd4926414e70f40e11af0c2e1f903123a28183de48d50af146d3d03b1469fa333ef4e17e181fe8efd19a1327b503641c55a353f0aac445a581e03c4cddeedbc3a8451c0dcafde00dce6dd02a86015d9c2361a406853b00967685763b937a0a82060cbed66c97785333f00b83af7447a3e284610a581860ad6042f74bb9606067cb5d5107dfecd3b36a7ed5260c95812af6fa8805a6ba42a6472cea00099fffebe28d43cee2af5616e465817bade30029df13522c50368f48af4072e3239820475b599fa9c941e4f40236133c2ea586de1e81311878ae487a0653d00cfe619e8d0b02602c8a040012bfffc9f6a6b23ae14e9f3ef8cb033aaa373cd4b7d12382003bf7f244c88d5c406f240688ecf0776b0b458b1e960459be524274ca390e4fcb021fd0f1c971589db14e9206f42212bde4c8243b04071e9470e51b87c9c8032deee7aa986e6b900f5e6c0e91456c01da1804556560c8be6fb72d0c0504ad46b930703827e05c0f3414e95c4a5a30408ca00a43d550aae9e803ed282911a87fc61c101df5ae19f8d71f25d80489e34f9d6cb3a8550c0c6f612c51bb5022b386040012bfffb99379516fc29c2b37ff2405b33983c3d761c1e62280705123acdae6a0dc0800247fff60c83270ffd0f2a8b24e96025b04f54eb39b1bd5040dadf4056b3024a98628e072643ffd7aca8e897d470060a5eefd940948e5f8a06925b11f042a04d40e619577249016c5728606826bbcd59daa1e9504005fd1cf20e4c6434e0819a2f37d2357e9fdcfc08002480009800027fff880005800038000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34393059756) (instOfNatNat (nat_lit 34393059756))) (@OfNat.ofNat Nat (nat_lit 34414660808) (instOfNatNat (nat_lit 34414660808))) (@OfNat.ofNat Nat (nat_lit 650952485194168070208653459478355306403604982444239863249791191174825091690778983434786165873694969240481513109104092401033079234093549930623283778601032937411839622724917908044364957697390876615389174903619631243705997729308737626400793798429496443409253826527298976457493785978557788152451683713880961682406325234118824957537561130678747227272492551229959590364848703618339420732304395287296615053698695493975932371170252617014900340477192900328070093492695644956784123907366505389017897967136125203371200302463113360859497958549102671506890737763887464892637447318955184452327605165511883740084087493868153076875545511274903415831519452862888973571669262671024978561382819795202468456897456500131704050725179383212295246476316806637846801395840915762849356676795357960457642409070118334082763201580676723619037954636462432872152748331409013712254273699847221845279319726364975992864435347684631765776471916955949646766809315655446785111749851380824364684468467143572364316963416504445962954878182066672048076433293719507233479044369198642752668142883587362914103479502622591612657330329228572014773963276305076487687912860150982528778406742201951339097762899813242721888235823944839985992098332321993481568188965853565391274884741585265526288397438558698350798646861724079126023668831494959692029741154919760016982176552107057079998018627274590316068993877330520996589907538083011446126865647155469449014563949098984984490853083951854891049733391112652573140528732468426374457159401205680467305799767099277468749533107860658990791837084778039646276568743137133945782231625447322235794215815377823285774502475581612065708397011555053294495644675368693227952051464490192758929391075023900661040261166012857469143455005518185791437098085091371941842653485059647754962015585223390844522761388644502331746739939083655192930927670984561555895143730257837723233636129334518467096809554153661875293690674741721800992558577010643850721634108094800003791757031635007609285715251071587013385249605814337041838133061453367681284577613537301693114050940956260716180859395066052325748952405983583687352156548087282759841674739428188042134766279124253152591955337370598397959512593952050665836591809660111830262627647248261593417135860713678189507413927562330668609363422564442014986977558319970717148753231788565248114501425408876404100228643376314077156538471792491586462033085408055381304622505576882934215407903817261391842464765801826659225263141703364509680084025291419252146089196932423312284206766858686154234074925604217844194188749527737491435523453584387101037488821184145430749970375862278397936396035335048954591218859604199380706870149215036137644673500951903892302406555633412665791507613624872676536101128926736930899252959953378430043556709614250364435426044336093510720154892262013082023121276367532104566007886388645914888553403584543666418293946624115414261908140069720850275353132715179782941364774756380493288520239406460183022140635805005086197451543051801223853684742276406904326988538213001809118946933616054164396830992709498823097906363052641545211866138659732382035609412552221639497578859274630079894415530240221985430052089885371560939815013068307535319786987703194480784707171011685360442135218506025916369793028886634790200006502022535565942456328) (instOfNatNat (nat_lit 650952485194168070208653459478355306403604982444239863249791191174825091690778983434786165873694969240481513109104092401033079234093549930623283778601032937411839622724917908044364957697390876615389174903619631243705997729308737626400793798429496443409253826527298976457493785978557788152451683713880961682406325234118824957537561130678747227272492551229959590364848703618339420732304395287296615053698695493975932371170252617014900340477192900328070093492695644956784123907366505389017897967136125203371200302463113360859497958549102671506890737763887464892637447318955184452327605165511883740084087493868153076875545511274903415831519452862888973571669262671024978561382819795202468456897456500131704050725179383212295246476316806637846801395840915762849356676795357960457642409070118334082763201580676723619037954636462432872152748331409013712254273699847221845279319726364975992864435347684631765776471916955949646766809315655446785111749851380824364684468467143572364316963416504445962954878182066672048076433293719507233479044369198642752668142883587362914103479502622591612657330329228572014773963276305076487687912860150982528778406742201951339097762899813242721888235823944839985992098332321993481568188965853565391274884741585265526288397438558698350798646861724079126023668831494959692029741154919760016982176552107057079998018627274590316068993877330520996589907538083011446126865647155469449014563949098984984490853083951854891049733391112652573140528732468426374457159401205680467305799767099277468749533107860658990791837084778039646276568743137133945782231625447322235794215815377823285774502475581612065708397011555053294495644675368693227952051464490192758929391075023900661040261166012857469143455005518185791437098085091371941842653485059647754962015585223390844522761388644502331746739939083655192930927670984561555895143730257837723233636129334518467096809554153661875293690674741721800992558577010643850721634108094800003791757031635007609285715251071587013385249605814337041838133061453367681284577613537301693114050940956260716180859395066052325748952405983583687352156548087282759841674739428188042134766279124253152591955337370598397959512593952050665836591809660111830262627647248261593417135860713678189507413927562330668609363422564442014986977558319970717148753231788565248114501425408876404100228643376314077156538471792491586462033085408055381304622505576882934215407903817261391842464765801826659225263141703364509680084025291419252146089196932423312284206766858686154234074925604217844194188749527737491435523453584387101037488821184145430749970375862278397936396035335048954591218859604199380706870149215036137644673500951903892302406555633412665791507613624872676536101128926736930899252959953378430043556709614250364435426044336093510720154892262013082023121276367532104566007886388645914888553403584543666418293946624115414261908140069720850275353132715179782941364774756380493288520239406460183022140635805005086197451543051801223853684742276406904326988538213001809118946933616054164396830992709498823097906363052641545211866138659732382035609412552221639497578859274630079894415530240221985430052089885371560939815013068307535319786987703194480784707171011685360442135218506025916369793028886634790200006502022535565942456328)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece636_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece636_q852_oai
