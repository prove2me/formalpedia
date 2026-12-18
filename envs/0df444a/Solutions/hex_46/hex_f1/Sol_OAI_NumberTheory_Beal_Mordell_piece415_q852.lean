-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece415_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:40.451635+00:00
-- url     : https://prove2.me/submissions/e478a1ad-fb06-4e99-a92a-d6df3e4bad25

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
private theorem piece415_q852_oai : Chunk 15364350312 15366857576 :=
  certify 0xc0029c0000400303ffff0939345cf2be91f4e93cb01b1d187a83c11b5ec2389a0377e739469bdfd96cf8cb001f312a3ab9557c82b5920117970d71f7e025d141cb01191a88703a96a74cd9e58188e79114f407775599b2c086784a1b4efb4512d02480d1d5979a2c4879158992c06cc959cb67264cf74e6480b8b3c277357b07d9e332c0518c0f143590a9872228161192ddf7a04e87ad45038074225c6e0144b7cb9200eab6730fc95eefffa47000c040cb1647ae00e58a06b33a007a41f14db0b1240548e7b7bac91f3f8186051f6b380e65ed021c1924071a90e2248f7532a6080f24abb48fcbb0a8db71c08f4aa4076933bc83058e072f77c6a966f984af401751e20a80b4dde758601b019d2430e429f297140c7be15f70c3cda05fe28085647291e883307830c068141dbe9a107bb97e2810b7817beb32b80b2bc501b93307964acc933dd8a03e63d4acf82140c78f1406467da69f0a03dffce2812aa39c918211683341032d67ff43adf946b88200a309788eb3a422e1040cc662b91807a2f252080d505f7da4e09a88f30c077943948617b81e3586009dc23d55aad369dd0406601d416578fceb9e081759bf8f71413b09efc0130d07ae7fb4ea57601ff26681413823cf219d340e1e2f891c47f994b7e01dbf024214262722f4026965a576a8d399c186066dfa245b5546eabb01819dfad2dfd6930df8072c86ad14ce2ea1ce952c0d90832cfe51cd7d5e8064a6b9141ffee2390074d2481f7588d5e4da9205722ce95c60dda38f404ddf59d09bda234c618e0325cb9ec89a15382f4083c2bd4a649e6497600a6df837d5c8f62b8dc700f0071f615ed46337a0735b679d7e0afd0e4001502a586643b0f78a2806ba1942d80fc58d3916ae859017afa2f49297b275d7e5fca7af2463a767a7f1b8f5c0283731445191075c7e82956a57e3ac7673d013ac510c858d00845393d93b2011fa19c81455b86e3d717fed238d2c7a817b56681a49c9f76869abc3610c0455bb62a956cba34b267dfac810485a03418c5dedbd34c34edef5376fffd5ce68086b3cfdd52cd8ed7060694c087c7fb88f238cb6de02000da53a5f36a642f240d62483abb3fc0dc5a08084239afd21673fa2eb3d45500ceb5bc5d3f0069b77954dcbd089c8c438b052c046a303459c80b0e8c1a4818e8be3b98292cb4e82ab11cf099a29eac4e381735bdcefb3730c68fc0d6b8548fb108788065e4807387d21777ab419fbcedad502aa4fef451a5761e1786a4dd742fadca3a52401f4419503f7af79bfd730a60678d49315118b32e0741803235edb8f11fe380fbf422a46178a4aec0cb24984b70e28cf27e015d6f2e3cce492ede0ef4f036cbc2733772e61b34c9ea5969e561f9b6e3340cd8d679601b8923026281393596371c07e6dc03e76c756b13350957030d6a81f226e5357ecace1b747fb1018926a9226a581cbb812c60c4e863070c02486d250ccea8560f0c0e8806cbcee222ef2bb52de1e61852427954be8e0143ba22fc0eb5482f0402b76fb02959c25be7c8e8eae068bc31fc0e8c6f0e3b34ab059a56ad33048a059e01d72f61bed63aecda8f1d621e2146bdfde381a8a66f120d82e410fc01fea4c32bb3da91e2e2804e8f0d8e0d9acc4e97564ba21d3e46671e5806ffb7e3daa3391a3d008624a87d3fe997f51b844aa05e2d347393d62c3a8005e80007800027fffe80003800018000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15364350312) (instOfNatNat (nat_lit 15364350312))) (@OfNat.ofNat Nat (nat_lit 15366857576) (instOfNatNat (nat_lit 15366857576))) (@OfNat.ofNat Nat (nat_lit 639914085057395556504424157583701941421218030297697134754541460064653352020356854638256881402094100790813069615433319343963053795500799730111339030113203932029760139377328714210378185579003576120372770912052625999181266018227282080436964083319251875255500203076106794648627368225459384063380577803989279214218571149198224758997833944423837222984083706373209611671559215222136764065851100119281136029270566204844988885862701396746603223140575320573842209727245331356788634793216930777774952033423116106208597779597357428691650320685191427727427618609071541595655030353593250816448469757752414930994906503019177009579348535948374516835924313086175137304823110349798842665410775774904764540640872979301214987171913789358386820434807186362780955145824652923132666236840053468546234966915436721810029509978546476535888217164942982663563038567792552127795406076411795501342342819561440534961317682451024935182460042591085832778994153426332382821541588475154290210218700833353624373789969966735877944314611067616901163306001885129762983648191180273606037098687288583004008586980968309260323297033642318437585816449201576509827430366059265858616895525493493761809302877539721003203797518911417935690276423017066583398058786468724008991341685112418921827077417147054679975318640926368423067807240348006776955117711684384032670872173397892897379999518061738299928730134136579773907715977157255032540394789656860517881334364055158816048973470615039329191511623676810538014652947370640044381388878732572394277360033042337263150710297577656732618386307949797130827244292002662600675124987894180922544504841036317832330907872860867107429874054752880123515383121557154428223837200704906825079812290832807187529910669752451534464964492446196444379638279621151352530612692350679214515194807815425815611508481590026403681594848075538748316101871324130151161091573653201516071411110172226050902177424913305283386482458804988773060488463352800763441754120711292263216713370719429953386222974290082757362800063400933357637893356175857907677046348447315009943049242872677211822085752877553936637658647480769102440356480394970705894727982320792268180581812717074456368690891221162178116180893237456437198393846716536159278833716151289222842928547793515178201237781611730787315534840152287217501539638299978817509283675049882758431535175615015227749415891797342366473843751898894578960330446824647863806389532334405775214463309860909736841404522920074311248336842973080855760030264676273132249663333636325191255558752044243529582821066365259978968524636689973581037948847413569997913075703311578560865873805244112663877445392931842536597339078339509152574689016375204286469626079958286227337556794196547658506377644098497540842746056267844587376475423485449632540310332346133108639426659709600410041726337485699255011682578095183245339153665167157150533034151535319395138079337780833008215748014935004493250639637846392293945898837463721625067482079029277909981425920344329627761115139) (instOfNatNat (nat_lit 639914085057395556504424157583701941421218030297697134754541460064653352020356854638256881402094100790813069615433319343963053795500799730111339030113203932029760139377328714210378185579003576120372770912052625999181266018227282080436964083319251875255500203076106794648627368225459384063380577803989279214218571149198224758997833944423837222984083706373209611671559215222136764065851100119281136029270566204844988885862701396746603223140575320573842209727245331356788634793216930777774952033423116106208597779597357428691650320685191427727427618609071541595655030353593250816448469757752414930994906503019177009579348535948374516835924313086175137304823110349798842665410775774904764540640872979301214987171913789358386820434807186362780955145824652923132666236840053468546234966915436721810029509978546476535888217164942982663563038567792552127795406076411795501342342819561440534961317682451024935182460042591085832778994153426332382821541588475154290210218700833353624373789969966735877944314611067616901163306001885129762983648191180273606037098687288583004008586980968309260323297033642318437585816449201576509827430366059265858616895525493493761809302877539721003203797518911417935690276423017066583398058786468724008991341685112418921827077417147054679975318640926368423067807240348006776955117711684384032670872173397892897379999518061738299928730134136579773907715977157255032540394789656860517881334364055158816048973470615039329191511623676810538014652947370640044381388878732572394277360033042337263150710297577656732618386307949797130827244292002662600675124987894180922544504841036317832330907872860867107429874054752880123515383121557154428223837200704906825079812290832807187529910669752451534464964492446196444379638279621151352530612692350679214515194807815425815611508481590026403681594848075538748316101871324130151161091573653201516071411110172226050902177424913305283386482458804988773060488463352800763441754120711292263216713370719429953386222974290082757362800063400933357637893356175857907677046348447315009943049242872677211822085752877553936637658647480769102440356480394970705894727982320792268180581812717074456368690891221162178116180893237456437198393846716536159278833716151289222842928547793515178201237781611730787315534840152287217501539638299978817509283675049882758431535175615015227749415891797342366473843751898894578960330446824647863806389532334405775214463309860909736841404522920074311248336842973080855760030264676273132249663333636325191255558752044243529582821066365259978968524636689973581037948847413569997913075703311578560865873805244112663877445392931842536597339078339509152574689016375204286469626079958286227337556794196547658506377644098497540842746056267844587376475423485449632540310332346133108639426659709600410041726337485699255011682578095183245339153665167157150533034151535319395138079337780833008215748014935004493250639637846392293945898837463721625067482079029277909981425920344329627761115139)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece415_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece415_q852_oai
