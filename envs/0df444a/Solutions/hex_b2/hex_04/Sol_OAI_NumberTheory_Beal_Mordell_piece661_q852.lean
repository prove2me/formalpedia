-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece661_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:02.846329+00:00
-- url     : https://prove2.me/submissions/70f579c5-01ac-4b3a-a54b-62735231fa87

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
private theorem piece661_q852_oai : Chunk 37728462756 37802643308 :=
  certify 0x30007300048fffd8fffd50000f0000d0000f0000d0000d0000b0000d0000b0000d0000b0000d0000b0000b000090002500008662a77344efdc73be352c0d87a067f36de21947a79601cababfd6b5b2cf9dfd3340bcdc78ce9677abbd17e9600c613bd8cf06b81b2984b03547a6b04b44d09716d92078e315ccafdcb95411c70300b8bdb020d1453f8201025e3fb4220390554c4b03cdc1c4abd37bb2fe82055c73bce6a1a6b74904080019800048001d800032734b7509cb2b553338e68084f68e6a2f4499b90307a52f6ac653e787eb9200e08b15f9a0e9754e5f24022bb1ee1401b6da5d6280163f8f3166a61fb903f898be4418da82d18203969686fd4176f8b58c702000860000e0008e0000cc088ee6a30ee4693f6380176132510a3477bf41005e858bdfb08ad9be779201e0bed19b8bd201d53b2407f06e23fd566625d2e281aa0730754f49cc19c100ea4f9dea83773e6ae8a040012c0001400134000108d3bf26bacbba627072403610a71e90e466ec8a64810fcc9c576d9b2bb6f9c90141806ff238d52094b02fb0c03f82bcde005b00f77e037f385065e9dab89ac303398835f31b7afe8878a0043585cf4fc0607fbf001f9e976b23fbcaf678a070a0854c49a0fb52ec3011241ead2c69c2372000618ff98ffde5c87040d1876ab79695601d6fc9b2b281c528c9c701d817d6f45dd1cb77a005af62569a647d9d0ed33402bff535ea51f8dbf758e076fb14030251aa61bf03c64fab2f4c60715ab8a00726501b70480d5a37c700bae0861a611eca0669e581cf6f8eac0779743efc0dea244c9b042139eb8601a628e21947f043b62ccb03373d9b6891657c05f801631bc47212ed37aa8c9030f7533f151c23677a0533c345eadc3c60223140bf3954c53c5c6e75e810004f000050004f00004449361efb37da4549d1c074904009d5201a3c0fe4819c5e64abf4b14d8c2c49000adf9960d5b00a2078a028300bc5617bff4a64d7482012dc32aceea148435c3008aef69797785f3b3cce5811a0967a72299ef04fc0dd67190bc50021451e648191af25d25fc80b20fc03397d7e58a0fc280e224801bece3599bea07aec013dfdfee3b7ad0a5986006c44806ab815e01fb03e4d70080bae72f0a7b8171f4001440000c00144000086b98559d52370be4fccb01b9dac3c5d37ea616339207138ee0ead8404ef7040b5eb45835df3764f5628093bb3896df1251c7c103e44838db5fb608e0299200ee9f981373c5fae406093578bf7c4c7d73ae481085e5b472b66716990c90126679706a0e6c376f6380a635df5f39105adc0800288000b800178000380003800008000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 37728462756) (instOfNatNat (nat_lit 37728462756))) (@OfNat.ofNat Nat (nat_lit 37802643308) (instOfNatNat (nat_lit 37802643308))) (@OfNat.ofNat Nat (nat_lit 59585952020505470908337435004147510940543070209705110257902728376373635765176823164459336831296774597689884266591703172059140298667910687108683730298117935103944451239619923740347965204257851290080174172041417103564737653618706399577717495264352227931436627819755907362347611582692622562053433995012422332005904275898654660138332603707509574311408059400752167579775990671441848424054406386199919121191653642460987370046827569824790386934494899785511487316815810150170080908803493272998668784281712187599090966435723224818832297130119528561266258028839150100051704587875332324369999144925832815484212358361673573284297670266347555560703255753355529313532787742475519847499072898963711522711890319156762070765922305704296851726338446430292468025871725622237388340369032173698480176315128517463708010617679452205025223233616815001450325701969921770811161953594955007212124876603992692585885609090774074209029759632670113900872807722144914432331113635641480900922613428308516626408989406823500077038810507047006652904171684578486942312325705825400274515815811517379435056482265240655352283936739530070758148007016815747547941044673583975613043839880759895737521268798928420621432706722448734642596970790538394990518278557693576784065032522006455929489108962011091749383854541983747040848659356091333816645919855846955588280285448932234958557977512405835569059174221252817004619606362911177192828833831235520997353499926449219390990171061220289588934480485038992167906994707526087712092836564992160705327985226731635004643305279956946583794102937761422827820056087653436742718668482525881286941967176019317409544079906213960813285857331117814286809007786187292466760406840425064366858215426270219565729155265669168986134828069822356409211347810014022904401901305867653855488730620922666444810236690698049919134369178656034146754740926293218661294471228108266147035639630353345178243997014703600632560644731670060728825493743383275182871713423941018346776400206087293128770043080011395706876112547682937149811328088766962182728352756174394140730385572726360005746644328028045756381448904674621174669706167171917620529868524581039935855872871260967606198974160011496737890274614700400213218345216783233931326100717662458183833943711116404542495642960476102188205744758504911899416822401800705869560466903822423818249) (instOfNatNat (nat_lit 59585952020505470908337435004147510940543070209705110257902728376373635765176823164459336831296774597689884266591703172059140298667910687108683730298117935103944451239619923740347965204257851290080174172041417103564737653618706399577717495264352227931436627819755907362347611582692622562053433995012422332005904275898654660138332603707509574311408059400752167579775990671441848424054406386199919121191653642460987370046827569824790386934494899785511487316815810150170080908803493272998668784281712187599090966435723224818832297130119528561266258028839150100051704587875332324369999144925832815484212358361673573284297670266347555560703255753355529313532787742475519847499072898963711522711890319156762070765922305704296851726338446430292468025871725622237388340369032173698480176315128517463708010617679452205025223233616815001450325701969921770811161953594955007212124876603992692585885609090774074209029759632670113900872807722144914432331113635641480900922613428308516626408989406823500077038810507047006652904171684578486942312325705825400274515815811517379435056482265240655352283936739530070758148007016815747547941044673583975613043839880759895737521268798928420621432706722448734642596970790538394990518278557693576784065032522006455929489108962011091749383854541983747040848659356091333816645919855846955588280285448932234958557977512405835569059174221252817004619606362911177192828833831235520997353499926449219390990171061220289588934480485038992167906994707526087712092836564992160705327985226731635004643305279956946583794102937761422827820056087653436742718668482525881286941967176019317409544079906213960813285857331117814286809007786187292466760406840425064366858215426270219565729155265669168986134828069822356409211347810014022904401901305867653855488730620922666444810236690698049919134369178656034146754740926293218661294471228108266147035639630353345178243997014703600632560644731670060728825493743383275182871713423941018346776400206087293128770043080011395706876112547682937149811328088766962182728352756174394140730385572726360005746644328028045756381448904674621174669706167171917620529868524581039935855872871260967606198974160011496737890274614700400213218345216783233931326100717662458183833943711116404542495642960476102188205744758504911899416822401800705869560466903822423818249)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece661_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece661_q852_oai
