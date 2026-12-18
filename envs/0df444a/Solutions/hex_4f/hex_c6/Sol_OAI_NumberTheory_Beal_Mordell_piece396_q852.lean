-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece396_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:56.500207+00:00
-- url     : https://prove2.me/submissions/9d799a97-25f4-4654-8040-9444dcb7ef60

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
private theorem piece396_q852_oai : Chunk 15206839848 15209356660 :=
  certify 0x76331f44cf6c16b35f805d3be5e70fd3cbb49c5029e2bd56da1c251197e380fc7564c2bc9ab9b3c103519924342717865e6181893d445c5cb6cb01c1036915df16c15a16c9f81c080a9145b3200c8c10046d8e200bc5250dd80736523dd679113e4891c0481db069fa530a2e2af9e881d1bdefc6f6f519b8fa7b6e42b44545ae55d4b9a0279d552cdc31d9f77f5995301ba170aed1bc8f69e15f162c2895093864c30356c84262cf2efaf7a045ee69423f67fdd9168cb03e6f93f0d0d5ad03782064630c9ad076c374717336298c32eb2081a703509ce5f8acac2db479246d3dcd0363d0ae6cef2a619f329b4b13a31cf6e40ceb055a0a248724ab7b2680991d768a10cf505ed5b9d231d48a11b121c98ef30a2036226779c941ac368004f7fffb8005d7fffac5dd719ee8c94014a8266804018c9eaa0a9f1cc3032c0fe73c5dd5cb3ea701189606328b7a44a57793abf24b00fa7ad6bb69a1d8bfd5920046dd827a5517a1b07d240c99673af229d25abdd648129d522406550834959f2c0aeaa8624cbf189ec678e0670e83543134b2054af2403d86554ff831fd1207e481a20d3b7674bbfe155f1c0c968bcd754d0ac111a8e0583b494d1d68dfc3fd1407d2f02d90dbc1ffde81717ebefd2ffb490d4c503feb398e816e195898203e3f96b26b0e5cb4bf030155ba371b4ab30b61819b80ba2215d87d42c1012eb835971472801d8206b59ad6b13079fc3f040d3f880bd1f018f7f7712680b5d2a5c91de679cec592c056dff6a621fc12dc81a9be3f10621f6744aaf2c02682f01095b4b1d7606ac3fa05c5215fc9cb140c6f42bf9c14f3efde816304894d13d3c88ec06d6fbfec93c107bd562813245bde92ee4bd352c503403e1cac3c50fe72067a42eee3ea6aaaac1f44f0361b1054f5a7cc10361809a24f3e8b26948702f3f655030a7f99246fc54271e6c1f8aee682c8b4f31ccb031b520f1196ebaaf5f807c9f6db7b3350c77b6d3bd503c8f8ed07dc9ec5b779eb5c13ea2f5177b8032c0555f5b2f349114b53e0896a816745cf5f2da8e5575a8d84457c5ae118a01f8a24554614de70f40c3fabf990a849b155860628237148057b8a2f402dfd04faf16fcf7b608e07e23a921b08db75abcbf1f56dbb2e7956f2f02af8b2855216e3ce0766e4f7719e7f440be4310c623f81875eae723c340ff7a055cc9033a0e1c609b17f777a07e06a664933a3d5a7accf465645f1bc1306abcec17fcf6240bb0c8cfca6df5569dc7540f7cb2719d462b65e61b6d0ed6804609665ccb03c3b6651d4a6da6522a2b9abc361130e120ec1978d91da91366e31ba257591fe516daa0153cd8807fb1fb2ea59582758d83a0e91bca5810f436bacf38e8b503f14f69a331785f246679a01dfd9ed77f70d7a8f401caa4689912b92c75959600c3afe40bcf8af03018180c0c06054ac7823aae009a3f76f3409bfc7c2de1de9146c8607763a0f599af5cae7e3394d673a76e3308302e8dd5cf08d8535143ab3f3e995b4826ad5c0d22725615cf582dc7877adfd2d9e72dd999f1c0bf53cc1a01fc4c4094fa516c3e5ee3d05c5c2065aad6398b54390ec850883d36a717d6981a6cba7156c444edbd8005e7fffc7fffb7fff780002800008000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15206839848) (instOfNatNat (nat_lit 15206839848))) (@OfNat.ofNat Nat (nat_lit 15209356660) (instOfNatNat (nat_lit 15209356660))) (@OfNat.ofNat Nat (nat_lit 126187351734914795872710306705553450419092577711806722643011240153734852149090032692341123013221689175059994029976277147132617600186273678137733018306180567091236750026867834612477603454356140324220608722350789498024658087171429050818999224070868596096230660936792859067217913325925271675582311084461287808641001626338719339331329071516351725935258000075192556914468754279637737251893096537326515910740450666695030097923169108496194062900141873024972591490894713462680691257593890175913418653296565332850424196669873919005419734879240155925666389040697380520712450995204510087232855458591662483617788651138589290771987942431934161759531600601834021245172822665671513285100213273239042855645091950842476623498783383189779327900537687619123674730193516064459741481287188348902000608071417101650195855103639957711947667400913062351964157699037119240242538619276430738990161315495357618462419467623057024853666264874798025414259670723223046331133889810135707281485065397228592406545734078125595615340849117666577444462807718624308166525007016096230545644379536388290282176164974390165830789117642587044958012672533506113246755446224246263323480126442643510794651375118084428153041761248564869132225895185392029118211297346791804755513053078016328536861032171535968640958931733816706145949128988768128234530607664898269513425874200135406183743959294712586065890313461656201772945878221735088031579156759198828696340279017328703625023675647900337491354383413554786274567727840968118401867707583373132808720281401686427449059050104928081891433237717480636460645978944412312484395848048550068150987976229661886584141115817861362875723787414520543379968909297134753847709164976578209858509907466361503024831966732781109358449746478695952991140597706465175809895207132576486773277217127522823005288829897223558659850251419469119033049322924351474418896122904398437137575457702348965002715510461681580213171794966133411064443825062287517069567749720241796250937517319144635237238360146678867248896616439003059347873148908850024204375519344050288701223860343045760445882832267814038755450837365842104143992738151862367545313363201055979689583311260618344142237073296496506193089472986785978542776366387219897656153221857699697074530317669821152307854544740272653435058972518751821053468271592870080861210142256307146911758134892694831951709840321119478886514334019332861738839556417997609931422554891862675153092478674675763374197737341938951270285801344590476032359301181025829204316771450596045427090780518148950562418740226856982953549036786986997212125332392650127697047432637719445380210286066952568768313055318392294566620046209393669875660602466939002893694067159811426041936000327489535251612329879222593585219128936686285959207945706547131911797708395348117390504610560818286235379726050353355159231523106620785772986371) (instOfNatNat (nat_lit 126187351734914795872710306705553450419092577711806722643011240153734852149090032692341123013221689175059994029976277147132617600186273678137733018306180567091236750026867834612477603454356140324220608722350789498024658087171429050818999224070868596096230660936792859067217913325925271675582311084461287808641001626338719339331329071516351725935258000075192556914468754279637737251893096537326515910740450666695030097923169108496194062900141873024972591490894713462680691257593890175913418653296565332850424196669873919005419734879240155925666389040697380520712450995204510087232855458591662483617788651138589290771987942431934161759531600601834021245172822665671513285100213273239042855645091950842476623498783383189779327900537687619123674730193516064459741481287188348902000608071417101650195855103639957711947667400913062351964157699037119240242538619276430738990161315495357618462419467623057024853666264874798025414259670723223046331133889810135707281485065397228592406545734078125595615340849117666577444462807718624308166525007016096230545644379536388290282176164974390165830789117642587044958012672533506113246755446224246263323480126442643510794651375118084428153041761248564869132225895185392029118211297346791804755513053078016328536861032171535968640958931733816706145949128988768128234530607664898269513425874200135406183743959294712586065890313461656201772945878221735088031579156759198828696340279017328703625023675647900337491354383413554786274567727840968118401867707583373132808720281401686427449059050104928081891433237717480636460645978944412312484395848048550068150987976229661886584141115817861362875723787414520543379968909297134753847709164976578209858509907466361503024831966732781109358449746478695952991140597706465175809895207132576486773277217127522823005288829897223558659850251419469119033049322924351474418896122904398437137575457702348965002715510461681580213171794966133411064443825062287517069567749720241796250937517319144635237238360146678867248896616439003059347873148908850024204375519344050288701223860343045760445882832267814038755450837365842104143992738151862367545313363201055979689583311260618344142237073296496506193089472986785978542776366387219897656153221857699697074530317669821152307854544740272653435058972518751821053468271592870080861210142256307146911758134892694831951709840321119478886514334019332861738839556417997609931422554891862675153092478674675763374197737341938951270285801344590476032359301181025829204316771450596045427090780518148950562418740226856982953549036786986997212125332392650127697047432637719445380210286066952568768313055318392294566620046209393669875660602466939002893694067159811426041936000327489535251612329879222593585219128936686285959207945706547131911797708395348117390504610560818286235379726050353355159231523106620785772986371)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece396_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece396_q852_oai
