-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece497_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:26.775268+00:00
-- url     : https://prove2.me/submissions/80325fc4-78de-4e3f-b17b-e18b7d531ce6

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
private theorem piece497_q852_oai : Chunk 22712851384 22716550012 :=
  certify 0x66b17894f65f401e218a022ca7e145166dd02bc302ebf6f7da805a4a34e180381c8b1951aae4a370c09e1c09a2a4d04db37e042c3945c5502ffeb35c703efe375fce1dcce058201bd53d79473a9b92bf03c74c5b947f00627782016b9208f01088ec5bf029ffd1135139c9b438207c8c4fa6dce4ded4020cb61d69a541b357e065395660c55b5f2fec301a0ec57d63e1cd9720669e7655e2512ab5027f3407f7dee75e6271b4de81421845baa00f7d5fbc5025522eb28a2e880dd8062d3ed45a5eab26efc0f7e49f147e3dc1ade80db64716d4d7a2cc2fc0ba93e8162b8b1adc81845c9f94b731bc08fc501ba16add23666c57203742d5ba46ccd8ae409eed23a28964b4bf7e06459dc1b4045ec17fc30307ee1fa38a0a0bdd80164918ab308eb5e5b0c026a430666a5233e90bac3ea81462896df9c09fadbd7c3b13c8a3fca11338601e3043bcfdb3631cdb0bb8d702823697527a24b771f1e2b6d7ee8a6a90c98c5f7540b2ec91b156e9d65edeaa45f50bb9952966f240af16c55139e8d88034e14c0ff3198056d3b2c0509a8c9d15c0f395e809d2cd677526c7c0330c0e2e2caf2314f985c804a358f21e83d8f0600c900c97512ae21f59c82808963216f2b5707140596e27c50e3fa52de81bd52ded8569a422bd00150bf13645523c42cf57a20431b00a2747f6c3f2a9242b1ad3adad952b8e88007b79552ec46bb8d3cf3367af28276dd8601fdb5f0241e8c8c6f400085bcc5b4aaa3b4e960ba60124e54b46a83e8b6f46a0251a0943e62f5afb9a0149a83033254aeccd5e0c775a1ab53669ce581dca7d8e4c5059ecefc03f00a8020a542c637c1b9e015760bd868ee2cae3b1def41087cfdfe9d7d0668034299129e0eab2e0695b8923315e33c38e07b4f905a8196821ef400ea0725d546c5b3a11e480238f080e425acc28383b6a73a04a3f4b8d6780738f80227d1a65b9006eac9ae171ce4df07ef395b2011660f32834fecb6ec88ff5e226aedff88e18072ddd4acaa9ab5d91338b2880a39e778e010b55f654cfeb195bf00be69f3a604acffc4a5cfa2050863140b40faed45f975883938009b98979a006342a2ec16a31800357ffff800407ffff317471e00035f124518e0490d90e981d18360ac3cb00fb2f34df93c1225dec65804a6ecc9bf36965a8bff2c0eb32a441fd68d25130996001adc0ad8eeec66f90c703dab5e61367b4672129920130cbd53539d934715c700c9618c0dcd95c3e0df92032a7132c62ec2883fcb24018d586bdc4fd7eff838e062e329e96b8df0f53c302652c79698772dc1ee1803da925eb723ba146245007ba6c1e0d5dd229858a0260171eec9cc9e4e7b1407569e7272df1a83a786019b0cd02f999a79624300c6617896383fa2f7a0532f4270f2a2b54964300956b46d3705b307f8207223c2de279159af704055f73eb70e2ce7f83909603dc1ed40963b3322f40a2c1bfee425eb32eaf7960525be4b82810713f571401f4c86bd95f24d727e030dd5ca09eed85fe77d240a31c31d7880bcfdde80921fb8cbf37c73e39f1c0e628c97629ac19a8102c8e66a1fdf637bd0323e5cbae82f99e7203e9c8598157ce07e3cc7033eda7c1a4830872b58a006574ea5a8ec6aeec81bcf02d20a9d3556826071f18784620f4e2ae5aff14037036ff4d7c2ff562db12881dff12a37005b8edbfc2c6b3937fcd93da7e015a7944babe660b1e4b53440c5173bbd0c645da770840061b06d127d1027cd0058a3dbdc2ceec6018200dae940744eb3fddafd23f540c89564b10c01ffdc779ad19b277c773aa383d2c03fe437f5e17110181b0a9e07f2cb8637f16b3b916a61f0945822df52e4802e7080be696686f648833c0270738214300b1a707afb503ee0de9891d71c0cb25fffeec484029e803feb68fd284ec82bff1cd032a3b84e66b399f3361807fc8213f08d6a006c1f39159002ee15dff857361e9d7a8e95d5b9145418614f00cde0da318d359ba756a084cd501a9ebf00f25bfc580c2dac4814ab1cb2062c039b0ee0c22ee3e8004080007800017fffd80002800008000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22712851384) (instOfNatNat (nat_lit 22712851384))) (@OfNat.ofNat Nat (nat_lit 22716550012) (instOfNatNat (nat_lit 22716550012))) (@OfNat.ofNat Nat (nat_lit 34082453908608681458694529270891488627490756818918655646539929985225698596194542339192746425813757222663024490455823436222944773379196313990790789881728964530005880271740706758314582088848646553610990582920114727692579321738650084370488301304508076884434642112077078061927094104836540198983699823111886208390784420443064010006917479513881710664631197033307819291383990167567175480337721866581476552803471178975973145515647761659805650871659613846280852999026332388756647446790264978674810710397043193635096092753764326741556349308929369151810967754851634376902876024753085518477384795649852393492688021010437213171878095723242785398020736733929139644747586625262316062269215139232695055697714054523679891688180390463646334767962949282019328533512459147797405479524664012929541445224775524354330599082558638643367106429314816798609804605684732449968429228898361440217851280390270934486117195465231395279433887532652609050144980106721732005053095713076643954863115670162536622826803260670689982646014351455934349951816192322844994869466114226789613455303828817961615067870661707708967771893692452105923634318836476137434744890273913322296584987066048379721084483980789694172550995417703935486571062849852270440303858244640181855577298711978003247445026045560192097681273135441339361726265732789823369492548397886062710413656754660192155466331111097268273147273329500770332209480451815581030683570001620829839422999804956057418861554365782388245165873237362654957499814264014199163947767127433066892370633561361643393031445848147266226842592992755513749844874695325615358897989628436050768509163694619407204521637589903282814268756957154893773587977721709454251995020637656260197924864832493290772391152162004886917901841327224421105663813490442247356293116422239315885890722165053312896621739537356792279933987584074046949156812753520810908807908529536323067617056418470613162690753309990764260642749140252295922286935311488621343969780256344290664795017869504209297843380800246595293696365746942960666369751688000386695042109425392344994092687902089075125035504360190055887248953187122009574741485257456202057382411121684211192954529284754897342536646488571269205387598559926769717277411986583350250688080543314880921597191360170856721819860655786185342746564448538462954115146050301492291884531412720602550189195902509546805824716065712588172136317165343089857415431896014989202107134039721021416339166177239402798430292826680205541956793315108686767964110195632156757320959613535142770177294086895544274573923347577420787813120946837454855726122115485599317114235179735941571010508948534187358040897707023551825904310318291320631898318146316463057613958773907234492347229538498416017176343354452804740963340380616170611635649725286585073926843253621775507102901232035452612778022327625964991723645916543060799293315751548863930737711069834225618709500157594493755406296257304232101740126472487243157927965189790965083039490066241496015881632482273398418183694477946828123729539302665085729959035716283194534465730906251685699303278911184844442243629358125044265916203405803764189066925122608586538852143129816205652090568881442672344238135937118205877771147518940967974664628147867090276418742397699278860882547026389849066850165662508681195831873220002305322227260302541897710749360440100970782062874134033535763867691255360470434184223457264574947456616545498346762450977624319434908481914113025481308433935294340839843803900958238466926232159460953397345151135397981822515559611210856395697409209181107984855950018264018604966599026810552325) (instOfNatNat (nat_lit 34082453908608681458694529270891488627490756818918655646539929985225698596194542339192746425813757222663024490455823436222944773379196313990790789881728964530005880271740706758314582088848646553610990582920114727692579321738650084370488301304508076884434642112077078061927094104836540198983699823111886208390784420443064010006917479513881710664631197033307819291383990167567175480337721866581476552803471178975973145515647761659805650871659613846280852999026332388756647446790264978674810710397043193635096092753764326741556349308929369151810967754851634376902876024753085518477384795649852393492688021010437213171878095723242785398020736733929139644747586625262316062269215139232695055697714054523679891688180390463646334767962949282019328533512459147797405479524664012929541445224775524354330599082558638643367106429314816798609804605684732449968429228898361440217851280390270934486117195465231395279433887532652609050144980106721732005053095713076643954863115670162536622826803260670689982646014351455934349951816192322844994869466114226789613455303828817961615067870661707708967771893692452105923634318836476137434744890273913322296584987066048379721084483980789694172550995417703935486571062849852270440303858244640181855577298711978003247445026045560192097681273135441339361726265732789823369492548397886062710413656754660192155466331111097268273147273329500770332209480451815581030683570001620829839422999804956057418861554365782388245165873237362654957499814264014199163947767127433066892370633561361643393031445848147266226842592992755513749844874695325615358897989628436050768509163694619407204521637589903282814268756957154893773587977721709454251995020637656260197924864832493290772391152162004886917901841327224421105663813490442247356293116422239315885890722165053312896621739537356792279933987584074046949156812753520810908807908529536323067617056418470613162690753309990764260642749140252295922286935311488621343969780256344290664795017869504209297843380800246595293696365746942960666369751688000386695042109425392344994092687902089075125035504360190055887248953187122009574741485257456202057382411121684211192954529284754897342536646488571269205387598559926769717277411986583350250688080543314880921597191360170856721819860655786185342746564448538462954115146050301492291884531412720602550189195902509546805824716065712588172136317165343089857415431896014989202107134039721021416339166177239402798430292826680205541956793315108686767964110195632156757320959613535142770177294086895544274573923347577420787813120946837454855726122115485599317114235179735941571010508948534187358040897707023551825904310318291320631898318146316463057613958773907234492347229538498416017176343354452804740963340380616170611635649725286585073926843253621775507102901232035452612778022327625964991723645916543060799293315751548863930737711069834225618709500157594493755406296257304232101740126472487243157927965189790965083039490066241496015881632482273398418183694477946828123729539302665085729959035716283194534465730906251685699303278911184844442243629358125044265916203405803764189066925122608586538852143129816205652090568881442672344238135937118205877771147518940967974664628147867090276418742397699278860882547026389849066850165662508681195831873220002305322227260302541897710749360440100970782062874134033535763867691255360470434184223457264574947456616545498346762450977624319434908481914113025481308433935294340839843803900958238466926232159460953397345151135397981822515559611210856395697409209181107984855950018264018604966599026810552325)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece497_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece497_q852_oai
