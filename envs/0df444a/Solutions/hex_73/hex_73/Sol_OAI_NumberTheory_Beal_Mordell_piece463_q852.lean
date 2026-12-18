-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece463_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:41:23.878254+00:00
-- url     : https://prove2.me/submissions/335e167c-5768-4245-8817-187d974d126c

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
private theorem piece463_q852_oai : Chunk 19126176784 19135184344 :=
  certify 0x2690751783375c4e1291c0e0338934bfdc8cb53fa4814a60d909ba3a01ed410258c13c74292364ebd565800f141eca1ad73dc8404900b62f560de5de8a8e6092015c832325d0774a46892407063f4665c521cdaa4a480d858b75171b832dd44502019579f3ecf0ccf7c8a063e53973047f2368f40c473459c6c1de080b22804afc06a3d0fcccaa24500c4c02aa9ea298c2a2180a0c0fcb17c205b8bbec0486052604226edfcbc8b10409b6c7dff2a04e190b8607699a4314245a2d990404e51804fe10090fe88601d82a6e2a50299e254301a71dd80d953fcea921806d9bf133a8a3e2c930c0cc99cb611359fc207e040027400071d381d6cfd26da1b57ccb0085375a24da724c5018a063e2c35c103f65cb9c300cb24ad78d512f467a04002a40006b8666bb7909a40f72c3f340284ce99333d9aa24288e045889a6327def47a26c701dac4f1e39821c9158202a6d5d44369ee6fe981240ca710a6fd067c8cd6e281d59c09db2879483903164676916755079d80f08f52701fbee8dc0ffc75d9d05e7cd717e03ca0ab2765492c5050409c5afd17ab17175440526809dd4bdc18d91b6624100fc96f9c7baa977029589a07e5ad1bb8dfacfb9edf2404f1848dbdefa44c1e81000a9000195c3b911b893e7cf6b6c901f21e20df7a8dbd1d356581bd0daf318c9d4fa7df1c0c980bbbe99d6a865abe480bee332de90426c23c100ecbfd6f158244ec206380f8538dad2188ba764c500e50367438f7c9a73e8a02775c933f51cda3d90404090557bf0348cd1e080a32902d38981473841011eb317787a2f3dc3963800db6a876a0014e08fc023660326f1145b843af9601d31749293856ec2bf00d09f95325f63b6a063d9a27e80dff9cd9ac702001560002d07ea1206d878f5622265805293b406e7df6610991c00084645eec1a26d288606a6a5909a0d43acda314074b918738c3f457e7e05012ca2f637df083b014180021b50d71bd19fdf6dc0cd501211b6a1bb81cb371fc002ac00052ba1800c6cac56873f4f3402ea0ac34c8b9123b7f64813250dcf6f8432057f0c09bc592baf1ceeea17228104278630c9c4e2b770c03842d2b4402cfb6e01bab2f9706243d86f40522415b112818b738e2802058ec639c7dce4b30c039dfc8b4638ce156411f227b60156a0cb9f578aa6e3d259c2e9ee21bb0f9cf32681e1cf106130fe0f514100f3a09f4f27c784384e9deab81bad0a2045757dedbb800558000890609130cb13af5a57fa68129c799399c7a16e2c172c0800548004d8000e8000680003800018000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19126176784) (instOfNatNat (nat_lit 19126176784))) (@OfNat.ofNat Nat (nat_lit 19135184344) (instOfNatNat (nat_lit 19135184344))) (@OfNat.ofNat Nat (nat_lit 110977020318696496472374194398836251501325468195919768978290121667713884828667897486821286701626904857816368277140894219254165825535728411759457882149624308617658146369599373632204460542054184560642903156498355400749973794177128434047968816737926578300819816422890967594501183332695214959037086790014985004071001021086067969081995217614608262898165718110104083631224134704856556289307341219111705405833125551296102337549745561308984476480005869070217587345030113133659338534874710968698891732420524318867123213936052812499641719751365657834884689129689739744537337219272025326683890071094792310885445331630121657542164482657405859262113199941476482434822687740043727294382641808087780608533005558496345028680205887885915121714097962102462357546215902327137113012946739939348139792717576857809167103334388913611758916901074075686518632339543824791359989602851495704980078070733821960926591479904782444552909898242177842542718051867612055144506610579651880462213062356534326265926597045793029050497668956883189124632053881570143443033339441438731197103934581644296861435644294113538333252528716409889858741880082321149494387857991767956204688303860767295022879151740719261497985996388079627753461953814078020617283340480506704952136666607408821465459839720356669601505460434435021708685921351795005302836599811135268517964422205226894498114194529666430255754804014372677308903787919623266798828176895989970626864342182341443566833171895951040268090559284387052511608435480760666313642295879061747767729011977239923266335200906677657697265573626670688701468443064916932249532570265248359668547645385346876519257568568243622324983033393726819428197111935309250058701306690158887224704661402709080125710803377905875638971455507659842801319401635932844111036112919065962930963428730855227607686159784484125946161457029659209626876985234068615301302351560972107392522026801913748313165485715134228042444252927059365659572278501064170511995954415615165854687309749574652434155344918123096037449748145832127173991166984122823117547381814164928057804910556134457921012860091397887803113544755335874180970338474474539087790107914960228421814524263346023195794567140975905509738951653455503595198423015461570766531872964470905186067409781398723191373828) (instOfNatNat (nat_lit 110977020318696496472374194398836251501325468195919768978290121667713884828667897486821286701626904857816368277140894219254165825535728411759457882149624308617658146369599373632204460542054184560642903156498355400749973794177128434047968816737926578300819816422890967594501183332695214959037086790014985004071001021086067969081995217614608262898165718110104083631224134704856556289307341219111705405833125551296102337549745561308984476480005869070217587345030113133659338534874710968698891732420524318867123213936052812499641719751365657834884689129689739744537337219272025326683890071094792310885445331630121657542164482657405859262113199941476482434822687740043727294382641808087780608533005558496345028680205887885915121714097962102462357546215902327137113012946739939348139792717576857809167103334388913611758916901074075686518632339543824791359989602851495704980078070733821960926591479904782444552909898242177842542718051867612055144506610579651880462213062356534326265926597045793029050497668956883189124632053881570143443033339441438731197103934581644296861435644294113538333252528716409889858741880082321149494387857991767956204688303860767295022879151740719261497985996388079627753461953814078020617283340480506704952136666607408821465459839720356669601505460434435021708685921351795005302836599811135268517964422205226894498114194529666430255754804014372677308903787919623266798828176895989970626864342182341443566833171895951040268090559284387052511608435480760666313642295879061747767729011977239923266335200906677657697265573626670688701468443064916932249532570265248359668547645385346876519257568568243622324983033393726819428197111935309250058701306690158887224704661402709080125710803377905875638971455507659842801319401635932844111036112919065962930963428730855227607686159784484125946161457029659209626876985234068615301302351560972107392522026801913748313165485715134228042444252927059365659572278501064170511995954415615165854687309749574652434155344918123096037449748145832127173991166984122823117547381814164928057804910556134457921012860091397887803113544755335874180970338474474539087790107914960228421814524263346023195794567140975905509738951653455503595198423015461570766531872964470905186067409781398723191373828)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece463_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece463_q852_oai
