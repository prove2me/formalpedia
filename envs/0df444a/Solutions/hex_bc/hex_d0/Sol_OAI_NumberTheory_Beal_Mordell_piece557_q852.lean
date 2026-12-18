-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece557_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:48.695578+00:00
-- url     : https://prove2.me/submissions/18479b8c-8e84-4798-998d-156daf5c1ef5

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
private theorem piece557_q852_oai : Chunk 26613452700 26626054276 :=
  certify 0x93a875e623879c5acac7013a78156c8fd03c5d81ae559469c876cfe9c4500ce6f99bae29986a04000640001c98ba64a6aba63285f1403151715d50b34cbac7e48100dd31ad16bc2ae92f1c031748a6b0ecc5dc53e280620a60375a8bf74cc100b88d366ca712d5b7a00a592cc4ba1f02a2522d2e3db005312603caaf1d271fc5ff046d1fe8f4f37d57340346eb5b64d0e92802e2801d078fbb08fc723900867c3180d2a7a6f8994b4aa01fddab951dc76c378003a80003548ec504064b1f330fe480221aab0387d95b20fc03336a06bd71df60c9f8e014b4016cfaa5ab5c7a4701d6be380cb5292b381a92006129833e0c44e9390c1f6d7031b111d480887f1b77f81350e7f3f7bbc3d00c8f969cfa68862c08b08a200b36ebeb8b18432fa000ea00008d1c33926fd55e9ff216581cf26b1ded46a10d335c900928ea3e8ccd65859c8a00793aa73b57fc559cc303854f877f13f852fbe18166ea544cf3693fb40c503b242ee248974d05d805422b9cb645e574066a4d0014c34a7a0f4827d67c2ca204732c75ef8a990d3c1c0458d2af9c99dc722807395d0f89965584ec037802a0234755d954679601b172447a31f4488290c5eb9740dbe4143895f28e6df105e7ce9d7561c12d31a3440110afd0e840ad86b0007300002d4cb04ad8e404d37720cd0299ec7bf07e2771b81267c899fffce341f084901a2b4b31c7fdd00658c9203ef8d29cd21dc3d5ebf240060858ba64cf4ee088601feddc7a3e8592f079140c86756cab1d5008a62281d77c8f75583f9fb341027519c56b1ae1345c82046c4c848ca140c7c3f027ffa0defde73d5c7a00d204e6a672844f3b02ac9136cf114178050673fec3c94de397892c03ad25ae8bf4e16772080094606b226b91d2e9be4d0323b12690801461e6d0df6d395ec687e891403af82482ca1f8f39e8048fffebf0f48e3a48b1c02b62a30734d1b65c66f537c5950886f78d140cce0b5020fcfca95e8070bb45be2a362757951c02bdd9d2c9ce5584001c40000179f594d4e974086257cb0034e9431dd15cf1466d075aa0491d078a81cafeee3d800377ffff2b62e7f49632149d7ec96015d4511c60ab73b164300b3a2976667534a49a892060aa82c8e471dd60043017b9d4576e905a34fc8a04287774fba38a53f3b1401029c6a36cf047a808606111875ca0ed9d0dd4301ed378cbf9faf6957a0114c09e701449423b027318054d3e5184cea6381859abd45a2d07713d000f3c269955eca9bac2381dce77a583a5f9a0ec0af2f450d0408936e067149e6f1b1acb5d82a4b0089945fe66bcfa032a863caa0337e2abac0c2d8d3e2efe48e6593997f6299960631479474b6f01b2f40983d195395951b787e0180d0af726ae1bd0f408003680007800067fffe80003800018000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26613452700) (instOfNatNat (nat_lit 26613452700))) (@OfNat.ofNat Nat (nat_lit 26626054276) (instOfNatNat (nat_lit 26626054276))) (@OfNat.ofNat Nat (nat_lit 496297483874341388407245806944844958605292322429662936666008874778380565333232658150081034427943028931293425772525911207612476588602723728885367654385451611198248705678671146919601555461906248056223181256767149886541089600263098120544959521114571763665116593179542126871309529019490875704827205781113102151906874422388431107296481117728179094474399509512356178911038622112170098147550250684879845031509083258296655477281309703842381742239025866978126559245840901309115538611584985142375666634192455329878979985779048584024824248925745174869609172514587358008332947864375174775976670107100874132440788319219041182313200559180642408241324906085571456380862198748768528937904847087882515142567301013362311348511297698976777672615761905763924345572266272940942931164573528729279563061368115410547100210050936479172283682976240112122402983670748333040394462715447538794955085306849752848484064580059813746129229434096582257373755746739467022709954171801256367205113115696072928856016827363759556830599071423475287101007803126277937811805006685277748897826392563364060391337984877669016057531274245860216551684384636382335905604537823289972759850835685716684416924768490736613462822116203389650675798923050476169928064553469789773440889438527341998267536043800813773138846913607807693912498539363663296015729539675953977578166492848166424488329848521305999099782798160277006911997542215626657117303339865565243205854716463603808522754230632439017069678813517288332992973111167948659322071043291994189044328533354156986035925661467583914867913932353804278205419499505212381300415948336750704544137478918124820492189116068713976328713166656857959083006461009245628715406248254653153257674072667005445222351736221122329993919677918101857928929329400635409637353580509144142241150723468024649075395885487330755912330560761639498483704972316227456235616569321951939425563192789343147801491799553577891241706905400899569302959578210709548855035807271007318341722164052080108616869036008921261344711081974052456727162214694613779205628418678348714870908571727174597675315294608690592635889148053576889098398654544743323596837131148583078559199887587337961007963712897773597025753312003389448749312930681581241415182608217766238070734359345812833184749040885567857014728633379509531523141801710744197131226916409926494059987739567840922588202964903236745443872630830794153135652372875397945282843922522425492681525890660984752785985981865376510115846) (instOfNatNat (nat_lit 496297483874341388407245806944844958605292322429662936666008874778380565333232658150081034427943028931293425772525911207612476588602723728885367654385451611198248705678671146919601555461906248056223181256767149886541089600263098120544959521114571763665116593179542126871309529019490875704827205781113102151906874422388431107296481117728179094474399509512356178911038622112170098147550250684879845031509083258296655477281309703842381742239025866978126559245840901309115538611584985142375666634192455329878979985779048584024824248925745174869609172514587358008332947864375174775976670107100874132440788319219041182313200559180642408241324906085571456380862198748768528937904847087882515142567301013362311348511297698976777672615761905763924345572266272940942931164573528729279563061368115410547100210050936479172283682976240112122402983670748333040394462715447538794955085306849752848484064580059813746129229434096582257373755746739467022709954171801256367205113115696072928856016827363759556830599071423475287101007803126277937811805006685277748897826392563364060391337984877669016057531274245860216551684384636382335905604537823289972759850835685716684416924768490736613462822116203389650675798923050476169928064553469789773440889438527341998267536043800813773138846913607807693912498539363663296015729539675953977578166492848166424488329848521305999099782798160277006911997542215626657117303339865565243205854716463603808522754230632439017069678813517288332992973111167948659322071043291994189044328533354156986035925661467583914867913932353804278205419499505212381300415948336750704544137478918124820492189116068713976328713166656857959083006461009245628715406248254653153257674072667005445222351736221122329993919677918101857928929329400635409637353580509144142241150723468024649075395885487330755912330560761639498483704972316227456235616569321951939425563192789343147801491799553577891241706905400899569302959578210709548855035807271007318341722164052080108616869036008921261344711081974052456727162214694613779205628418678348714870908571727174597675315294608690592635889148053576889098398654544743323596837131148583078559199887587337961007963712897773597025753312003389448749312930681581241415182608217766238070734359345812833184749040885567857014728633379509531523141801710744197131226916409926494059987739567840922588202964903236745443872630830794153135652372875397945282843922522425492681525890660984752785985981865376510115846)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece557_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece557_q852_oai
