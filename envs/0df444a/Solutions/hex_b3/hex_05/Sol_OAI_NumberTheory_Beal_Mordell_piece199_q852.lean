-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece199_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:43.830032+00:00
-- url     : https://prove2.me/submissions/0630130c-8b7f-4f13-ad3e-fbb255d33e55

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
private theorem piece199_q852_oai : Chunk 7518248544 7524236912 :=
  certify 0x9d43d740d5274ccd9040ceb1746b741b0c217e050ac5f4768e243278db64f0200d6e00cde8cfc43677b953c1ce976781388a47043b772025a7273c0a3ec7bfe36d09ac91039604e4f3c763d8f874b409cb02742c9fb71baae3fb302581300abdf39656321eb28cd0269160c0b6e312924cd79a043ec68cec3e5cbcb157240803768034aa5aa7b0665d6366dfd4f9e04ea246ee7e4d8ebdb30dcf028b3093e29f18af081d19a055163c09cedf6b489847025f4095c96cc0db0920658128e7dfc1f1877cecf51c0974ff5162e24179285c960575c76288fdc788cf11240985a6f583bf19000368e0527b36a48feddbced73240dc303db0bfee6ee3848e04fe1f1dc57c3311a6514b026dc3167956cb76bb6882781354024454b53dcb5dbab3c099fc092211d09ee90d7b9e0401c3c01ae51e1a592c6f8a994a2f240803998036f9956b2d52ad1016aa038a88157397dd3fe8b2f74ec502a0ce08d11b5ea9011da580ad22a3fdabe35ba641024ef120b51bc94b5847658129875255160ddec3b804d026f21440c30948bfb809203ac2a1c0632111149040a22b50ff1e6aea81dce481477476185f4fe00193c4d0238eeff9cf519afa4aa920401b89abbcab97295d47026a5edc06ae744388f769a0401d5c01c14a912ee6a94cbdde16becf026ee96a216e98a881bdea78106a463bea4006fc8a2b2c0967ddac87a941fe169f9604e6d9782e273ad99d040b0f5ffa965f0181da126681354f9f22afe37a107944d0251e2c230e10c3698be43a20401dec01ca535a90f3019df5a5e829340be9754461c042db24624810079f0074f233234128f0345e159993c09a14bff771a5787c078d9e04b507b864594c6e024a5340968224a03d8db96ad4e39e046508a77c72b1a82b524b02738285ce975b04682be5a20401f1401dd510f73dffd9ae9f33f025792a1351e85804d9a967813a5c3246c694f7f0c52cd029939dca91f7a33dff609a04c310bbfd73ddb2db99240a82422437ecb0d2ac464813277e3ef56c3976f46b4d02a2655c3fbf9c5be02c9204dd3c2749d974adccd65340dc42939768b37ea07e0556940829b8bed34fe04b0266462d136f426d4f914ea20401fa401e7516e546817f0ddaa03df34080407803e1960a286b8e9b37ee2309604fb473726f3d054fd6d24096b2491ca97adcf2bdb66812ec0f01d071e0d48cc313c080419804127ffba7ffae800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7518248544) (instOfNatNat (nat_lit 7518248544))) (@OfNat.ofNat Nat (nat_lit 7524236912) (instOfNatNat (nat_lit 7524236912))) (@OfNat.ofNat Nat (nat_lit 2804152075421878172694866601243403856889166306120916873877959921220174420697792741476945264047901747242823233320942895549312586359680324072111179236325623070281911780332538196345282426018623348546397459553555129983105473683370605638235810807565778846144774914800694701415734923492735681291046443051224205733940939082060800495884509555408491137233044654864684401847586729757430108214979061465039455558362835655223258388133355918608300196517761703354550168824374579385843249981411149300682377329151887262171434586988250876709526261276738003084091663011165073886872708103978366666830004315588005367366438838834179320892131202698636524724823898438998418937341734287472295094616708872169899358673803834113880139624670228676055747805295067724025254435020216288202080810654815587182285568676401629836968979325669315749912821510852846692208082104005996471621787227349563934049614305274656532959061405879942397542518752650936436402859108727026555298844675710999603419255547874769963174169561288008184891173303414538083389060104631381668815930967875454042875464892565572943064812436057161364443858569681234827009943791267618430755855166081599021060755726085993081325675542160465765048979951095773641600967484615289740745421047321713184029938081972668709698009059522317153437423495335459545732477271111494185660388930203736138816771375813353889629234208864408339672398283443796461863845272793813869615974619054352834056371505742813943230684708703498097390649019948461155599993344917776864059027832105279601957442855903195490865645633613548689755359834809248680262238334671182963380117017273478172233374101635722860706573444876865579870450938973802054047359305229585147778721039674227389022445609848672169360800116469435545182736037586103274193216265240225076553131350568311438108775785502782023845594619130674779968218902422213378410353948014971378447463709835001382484592200182994980867069954528029821128042569520085116700706718341105131932131343490632423013455044156324530124047483737422600719820079645613037691579234664619389420591965469695245209863929622877136055383619714549609836873356639128026813215795019950401401554197807105) (instOfNatNat (nat_lit 2804152075421878172694866601243403856889166306120916873877959921220174420697792741476945264047901747242823233320942895549312586359680324072111179236325623070281911780332538196345282426018623348546397459553555129983105473683370605638235810807565778846144774914800694701415734923492735681291046443051224205733940939082060800495884509555408491137233044654864684401847586729757430108214979061465039455558362835655223258388133355918608300196517761703354550168824374579385843249981411149300682377329151887262171434586988250876709526261276738003084091663011165073886872708103978366666830004315588005367366438838834179320892131202698636524724823898438998418937341734287472295094616708872169899358673803834113880139624670228676055747805295067724025254435020216288202080810654815587182285568676401629836968979325669315749912821510852846692208082104005996471621787227349563934049614305274656532959061405879942397542518752650936436402859108727026555298844675710999603419255547874769963174169561288008184891173303414538083389060104631381668815930967875454042875464892565572943064812436057161364443858569681234827009943791267618430755855166081599021060755726085993081325675542160465765048979951095773641600967484615289740745421047321713184029938081972668709698009059522317153437423495335459545732477271111494185660388930203736138816771375813353889629234208864408339672398283443796461863845272793813869615974619054352834056371505742813943230684708703498097390649019948461155599993344917776864059027832105279601957442855903195490865645633613548689755359834809248680262238334671182963380117017273478172233374101635722860706573444876865579870450938973802054047359305229585147778721039674227389022445609848672169360800116469435545182736037586103274193216265240225076553131350568311438108775785502782023845594619130674779968218902422213378410353948014971378447463709835001382484592200182994980867069954528029821128042569520085116700706718341105131932131343490632423013455044156324530124047483737422600719820079645613037691579234664619389420591965469695245209863929622877136055383619714549609836873356639128026813215795019950401401554197807105)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece199_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece199_q852_oai
