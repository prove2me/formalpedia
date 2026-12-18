-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece524_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:20.720306+00:00
-- url     : https://prove2.me/submissions/ac4c50fb-f941-4c91-a4c5-f48bdb56e61a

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
private theorem piece524_q852_oai : Chunk 23138656496 23145772732 :=
  certify 0x2e55dd0e3899c104cfc0326859f5967a4be7606b1bb66884b31b7981724095df2c5e4a66d02760160c390f2889757504c700b3e3af406b806f720151cee2a3c38c4eeb75240c3628ad7b472e2ae40096027b7333b989768d401c5eb7897181e92a7e04fd6765bf8437b063f009c1325626b9e147895f9a073eb66215ccea800f40f46f0f0651d133ab7e018f9009c48c3b58e50400cd0d83563f85d4b7e06e80781422fd8a05f43037f22844c421b0a79f8047e73bec8285fbb90200051fffabcefaf92e6ebe2b6239920385d2ac6fe2b653e3cb2400051d3fd79c7d3373664803947c99e83d5850830c024899e72796d5ddcb68e06f0042f9742f7860f2c70303a1cbb5f5766225f811591f837094422a0fc0ff6fcf616179745e218e06e73b0f4038c388af40c6e9f0ed32b8624de806eb463eac7d185ef3c5035b30ba27147f16a01d553ffbb02a8a2a8dd734066f56d63bf7579597e007828eb240a4e7ba90408adddad29bde5c057e00b4021cc178add7af40dc48ab374a267213c86012588847a196ff9d7f1408fd23291b7bc448a986040019bfff466a39461cbeaa31a8c300627ab4b835ec9ab9ca2580f2fd0aacd694248c9672c01e9385e2cfef28d4e0801576acfd914939c42b1c0ff3c2d3ed6b18dce428e01e47ac4c7126c3e7c17240ab4c1bb03bda4a7a088e041fd4c491f0a86fccd140f6adc14a9051591c80bf401140e91b9f5b3450202ee07d8d1b0ed5d8134b26e39826eaae041014feb7192d24a5adce1804b688dd1b43190f0b0c0e98b770b1af639e57e075ad223da43d7484bf0370fde6ffc8ca070208a06fe973b8d4452fec3f03432a45ee603b76693d19a0761fd50c2773ccbabf00f99a413623c8d8a78892060c509846d9ba0cb9c303649778f8f3848b8df80e806b41d9e3af6bd6b49018c8c0673caea59b81af1e3f93fc062fee3584d02de34de7388c7824df8043b566b7d5c5f718fc0da47169208d7e959e8186752b208e573b6810c0f3db3ba1e7bee33ea08016b193a00ccabba8c102f82ecddf91585949218138f9bcd6f95d61f030c0c43782eaa23e7bbcea2814852b31fb42dd70ec10389662c1bc1b15e482181b5b980c8f0a4d68ec0d4fce2124a42c78b8860031fcf4811bd37da25140b57d75ebf3357f190860742e097140d0a898d040ca12eb8fe4b99ec89228028f628414a6e0c5094500f14695c649e6243f8200b245a1e447521fac7140800337ffe6fc654f2d6044d7394e281601fa00ddfa65aea6c4900884286af478ee6ec199205cc34008ec8bc57ec7c703b822e0095653d14b86380f1c1bc7eb4985e9ec1033c9658361600ca4d82046a41a846d2c0261d4fcb00429c67cdbd6afb67a07b6a4d12ea35645050400c0701ea152825586081fe217684fa4ca419c100f671903c2b8d2e90b8a07bd0742ea518be0b543025c664f42ee9ad806d8a01630e2dfaa456a472ec70321e90551d5cd87386181b94e9b5fe9504f63631c07bb8578eb862fbc0238e04001a3fff223eabd97dba83b6ceae4b00fa2e00aff52402c408a58114bda404d2a961f410c0cf164e4f87f373dfe081cde6ab3ac58c92e2631c0800358002c7fff87fff280005800038000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23138656496) (instOfNatNat (nat_lit 23138656496))) (@OfNat.ofNat Nat (nat_lit 23145772732) (instOfNatNat (nat_lit 23145772732))) (@OfNat.ofNat Nat (nat_lit 10983800826987483333670639603277972435238427281674544111859801933240204719524462983178777716406897916870815909309012090974569106445007668652790617249160205435866315343244796459098718249024241660046203042434473331457932443638143714529453308326875362495052974430553126224844162448507375419073901962484676827786475963332689231518473989361338215367224433911865870289626535280037437886702452993301597459478641741521444725140451786396995977226628046307237392687198437903984996515257612639497702062254078023342799995371853092365036518552891776590926914938208352617869014604664179537607771520950088483618634991771961950876949812037829455775776019715908183235230858735357644290678211363711955271318139756396935757050094122253164428566790536743714577998479203084694810789164669947431770990484569636373653559568310702459040913077731609732544836494755403595371573918167863084928483210373697054969005722249754360907509557406959820279626514793189176143874455756926072667159433232266511713228981782107434764714155570769285300361655014863762244434379886700782034675216603240921337017443054932870887750078338555401822943395422429710943895056185676736299525506240483720740347495974583573923159752276087482241933526234300143492414272126691912372603775455605254454861906594884426949058953281295104677097626646056360133074072502114838371339301454593176662221144381880959969896423024582808525006509428346140882253420924749123678344903937884772898143854763458372888897392813956226045612406504212580252200605080475810819540379092491805944166741916564359903112397915329796787962452459044505663721666423684885637467143072805837223063421272291951279601966669983061358257055948243709553729381513716353989540994573936082438422024252356789360979735589013140926331829852175401061948868671437686463790313167350832578695903951789869902065038226933179349412143814041835886974171767956720333894925042835517324310896095799048891627380026313821143027322751154322229895463925505113172436495531421485398903634134735817460940385986685465882449886365163788646063125245651093135372954580778494792208769648704977602896664138799158684052255488572743947819047810194166331919378490452175401953188718987360323910202738392494088178258014916828764822201755264723301454618901788278564807426347174518689895543000223685819680108417753770130236189757154680128538145718952053955728434514371295348212295387293987068485069487526204889985385155428420966473106121760118135138787301883085210172936772538044563625835357031054391947903854335739290140305494223965608603667585865605992431177302575056803359402677638217787784711533411540623376092607355118718713622705418441696840413134561662683445032426249300240386766089726034448185962825260932434868601550295938920469042144096739302768840360347415711138917809723727842035865963954533231267779771582618957654786053) (instOfNatNat (nat_lit 10983800826987483333670639603277972435238427281674544111859801933240204719524462983178777716406897916870815909309012090974569106445007668652790617249160205435866315343244796459098718249024241660046203042434473331457932443638143714529453308326875362495052974430553126224844162448507375419073901962484676827786475963332689231518473989361338215367224433911865870289626535280037437886702452993301597459478641741521444725140451786396995977226628046307237392687198437903984996515257612639497702062254078023342799995371853092365036518552891776590926914938208352617869014604664179537607771520950088483618634991771961950876949812037829455775776019715908183235230858735357644290678211363711955271318139756396935757050094122253164428566790536743714577998479203084694810789164669947431770990484569636373653559568310702459040913077731609732544836494755403595371573918167863084928483210373697054969005722249754360907509557406959820279626514793189176143874455756926072667159433232266511713228981782107434764714155570769285300361655014863762244434379886700782034675216603240921337017443054932870887750078338555401822943395422429710943895056185676736299525506240483720740347495974583573923159752276087482241933526234300143492414272126691912372603775455605254454861906594884426949058953281295104677097626646056360133074072502114838371339301454593176662221144381880959969896423024582808525006509428346140882253420924749123678344903937884772898143854763458372888897392813956226045612406504212580252200605080475810819540379092491805944166741916564359903112397915329796787962452459044505663721666423684885637467143072805837223063421272291951279601966669983061358257055948243709553729381513716353989540994573936082438422024252356789360979735589013140926331829852175401061948868671437686463790313167350832578695903951789869902065038226933179349412143814041835886974171767956720333894925042835517324310896095799048891627380026313821143027322751154322229895463925505113172436495531421485398903634134735817460940385986685465882449886365163788646063125245651093135372954580778494792208769648704977602896664138799158684052255488572743947819047810194166331919378490452175401953188718987360323910202738392494088178258014916828764822201755264723301454618901788278564807426347174518689895543000223685819680108417753770130236189757154680128538145718952053955728434514371295348212295387293987068485069487526204889985385155428420966473106121760118135138787301883085210172936772538044563625835357031054391947903854335739290140305494223965608603667585865605992431177302575056803359402677638217787784711533411540623376092607355118718713622705418441696840413134561662683445032426249300240386766089726034448185962825260932434868601550295938920469042144096739302768840360347415711138917809723727842035865963954533231267779771582618957654786053)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece524_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece524_q852_oai
