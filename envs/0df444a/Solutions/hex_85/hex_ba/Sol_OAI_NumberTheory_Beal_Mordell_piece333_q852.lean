-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece333_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:49.695482+00:00
-- url     : https://prove2.me/submissions/6690bc32-4fd6-4464-8879-64f349009cd5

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
private theorem piece333_q852_oai : Chunk 11454734792 11456559656 :=
  certify 0xe9b8fa72b54d1c0f8e653405829afb4b0aacf9b9e09da6063bc364e13c697b6ee5b2ad3d2fce05a067f920754460bddbf7a068533dcffef8ce1bdb7237af4c20d0b3ddc287ccf3b52ebe982b5c0ca21baac7678f1a779e024d055d48010e43e4d01fa7da83725097b6082064773e2fa5d6e79b99a54f9210478cd23345317ecc76d8b2f302efdacef860484cb4c0ab6ad2f0ee9ba9a7b202d8ccf63c050c3b0c0b72d511b837b7f6e06222dbf555b2d7b6fc30248806b008f077110e18076d8a691f29ae639036fbc14622b1995b80f4f41a07ef3b169414500a87bbe00e007bf17a0629572754e0e3b1544c700cc0686430d850ad7a040016bfffa4bc6d720a3440e84927cb005c37f4a23a8a83c3f638044e22e1557940174abc9039457eca27bd579d73ae581210e1977d8a102881dc9022a4bd0bec350efad38a01cc51927d29fc30601b240c6f6ce224dce2cc780e48031ff92dbfa233fca1c50397654ed75f5fbc2e2e381394863383b86e599591c0e9e37cbde08dff5c2081620e3ec78449fe1ec1028bede97df32857157e381894215b1dd317af0b0c0e03e394ee5fe68289e281a7396c6fcc955d09b0c0f0d99a468a23dfb76047efb21ff76b1aecbf0322dea394e2595939f806560f44ec5ee206afc03980d3492df6afe7f94960467054bbd37f44f3bf03546a98f337de64b95d25815b266a15dd7eaec97332c0fa58934b8306a5cbb86011ed8191a369b6d40ad487fee594a588055cbe8122da0acc01002d46c83f2b34ee08096440a9b9ef65d7361e4f4c08b084168e3dff65ee5bc7c77f2b4cd961d73cf0291e3b8f190e5f872e180b760ad5e7fa1f975b78d5103235930f293c6e1b787c0c8e9e12187abe37c903ca7b5c498cb4f477a023c104cb27fd82743930cf00ce52109c53d573c4004208dcd39cd9a3c903050262fa56e47234e51dc6bc924ff12fca846644522e8549e7bdee3bc12f397099e03df95132ae05db2e6ef0844a1f6a18b9da238141e4e69b75cdd99efc0da86b5a1e8db8da6a0d052583e7f9f5e3bb9808a07d5d7fffdbac6c393b80e9f51041aacb7e06ee7c85f5ff464b87040c158c96395b3820f80ea4eacd635c113f28cbef62711ea509815ac29cbbb4b16179e00e5e80fb89cf62d3c71f58e88efc0df9198606c52bab70bf765892a9644b6703361ca181d3e889d17037629077e81c66e246b2668bc57008aeaefe093f075b7ba751b1215e35f61d94500e6c9cd47de8b023398a04fecf4ee7ce70d49bf0193e39e50ce1ccf7202c40e3c66db2b4092e9fb595927eda81a3d57aa355a1f0f6c101889f4fea409a45b81cd5dde37f03ea5eff11c0790e0819850abd4de80887aa537bd9b5e52fc0ddebf0531dbab76e01ad100117135b98a03140f30d3744026cf86de814a937377aedce4bbd03783f8fb4358ebc5d805af88f7a50c25a84fc0c99310e877b7e11c28607df5a89e4e2dc413b005adb7ab7ff051dc8963805332270e72f91dbafc0143f04f364d17ba3498e00034507516273550f408007e7fff3a0741216871077f3a25960518d92afd7f97e9c05e4b01de24a768907ba621ef9206ed065c5c326a6ae0bc7002f9ab1644e3da16161819ce7bbc973b84f96cc5020c948db34dee3c72820368ddbe6e7744cb6857240fe4a8fc4ddec8d5760574613dd0e064918147240d4dacb98048dc26a8656681c3ba5a6ff81538d8fc048f0a8e65fe1aa48f38e00da3f7d5e6d1cc3beab9568453b89b5355796046a4800f612a22133040e2d721ed73cf9ba2e18247af3d8b0ef022a4829c70545a93dd51a1ebaebeb05ff1e9aa01bb6454d1db5a8ae3e6eac5575c0e9d9676081be8df90e10f696dc0800808001a7fff67fff280002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11454734792) (instOfNatNat (nat_lit 11454734792))) (@OfNat.ofNat Nat (nat_lit 11456559656) (instOfNatNat (nat_lit 11456559656))) (@OfNat.ofNat Nat (nat_lit 1943273124150579417095680912171996783904479792490178434463243259354184047455569739832306417378888146488526418702414834911264492549787837389011326578472015795399224720742189147742715036851134323252420465224622472290869163713522644505305378294191137419840054609993289186166580757892821593836331801529889625508747489297379541795548330651107963259431258608973854781281468615037596395077610387072792866174750422160518862170754881522485583277102207826009908192236917580363898789377904071960642478016651027158438975923776592900509886814192790015158794170876481405369928101512586049815208817918659857276669246996259839855763344414371968079949828760146494407890949911792942582071246595066283825809240690605248253639033857846482199861691914450442292644691665937020975666382952110471047257602943224142845807556550390869293644363006788772545318668824576414158222853949782469426998342134123398802330469164489838754902129944263146514027172836291325977604620753932929595375712697084373041573515678322165338756407426719949542040245500040518141966545712352885052513247999619594061506050058238617611248183173774961706729221073356510885787003481143873455698118769194064072472415328862758125519529438109571492585434901576510426486031537478713367744072642531653771050142574478388445649812587321115941249406380243664923262543811218189005963918475280913642118398621475133417009166174662711404349667688875947244528694184522210599677328835379512729912951425618485076625901766510841277304852161178813884898025748110927874516890675372734068697484763729857231556866396093996549232854821561388033852084030537178453222949564687009918580756079799653255901602325583897766483144612264051003947833189779856181050807825472991170499596073336570383404429383795082354478522771734055120599634548694733620035606957360668126843831595763542767647074185524378715083487008847258299161134234302867358999796690379779098855383103086281964119069551307781288673413800295252410949237364740786239990183144422845076133743962720397881189383552307732656963839782717140540913600243645188587606623507709094260798064969932866687772516766071245689460469836536870666955810526455469231841929387061288232873669088325701070230916855124361693459870340926166695545223684637092055267466771098674403464989639257792730617030256265657176475915187637511996532202019418264839765458133895343249226501450939800004002657592335233961139430438869810677527010751211368558041708509081719821824800349356657740227123736823756751679972938308215823878173219087561880744628559903301380077394096785540726771972042967985911679394318093445752962053381763306949492813391770795393793539657096607671575923697226243721005418736098367948085178516503902787022534792014393770323072097499377447521551260794276344010401231819310939091072088994345280793096579534950945867003626395471841344083870403395552117600641081617514224451603530293313299210013178395231756500926988761505408824663071193987468895141106946814442635631656175117282712159849498708026416244363464179626986133254733470215094182745928895504037667830734702707755462591422649808343245541789840707621906962152869327714511211901930318834051895390174021943199727364003820425526910666008027657402940629092949323637682717195400878222281759854166044708014842377455266624546453524496603676674) (instOfNatNat (nat_lit 1943273124150579417095680912171996783904479792490178434463243259354184047455569739832306417378888146488526418702414834911264492549787837389011326578472015795399224720742189147742715036851134323252420465224622472290869163713522644505305378294191137419840054609993289186166580757892821593836331801529889625508747489297379541795548330651107963259431258608973854781281468615037596395077610387072792866174750422160518862170754881522485583277102207826009908192236917580363898789377904071960642478016651027158438975923776592900509886814192790015158794170876481405369928101512586049815208817918659857276669246996259839855763344414371968079949828760146494407890949911792942582071246595066283825809240690605248253639033857846482199861691914450442292644691665937020975666382952110471047257602943224142845807556550390869293644363006788772545318668824576414158222853949782469426998342134123398802330469164489838754902129944263146514027172836291325977604620753932929595375712697084373041573515678322165338756407426719949542040245500040518141966545712352885052513247999619594061506050058238617611248183173774961706729221073356510885787003481143873455698118769194064072472415328862758125519529438109571492585434901576510426486031537478713367744072642531653771050142574478388445649812587321115941249406380243664923262543811218189005963918475280913642118398621475133417009166174662711404349667688875947244528694184522210599677328835379512729912951425618485076625901766510841277304852161178813884898025748110927874516890675372734068697484763729857231556866396093996549232854821561388033852084030537178453222949564687009918580756079799653255901602325583897766483144612264051003947833189779856181050807825472991170499596073336570383404429383795082354478522771734055120599634548694733620035606957360668126843831595763542767647074185524378715083487008847258299161134234302867358999796690379779098855383103086281964119069551307781288673413800295252410949237364740786239990183144422845076133743962720397881189383552307732656963839782717140540913600243645188587606623507709094260798064969932866687772516766071245689460469836536870666955810526455469231841929387061288232873669088325701070230916855124361693459870340926166695545223684637092055267466771098674403464989639257792730617030256265657176475915187637511996532202019418264839765458133895343249226501450939800004002657592335233961139430438869810677527010751211368558041708509081719821824800349356657740227123736823756751679972938308215823878173219087561880744628559903301380077394096785540726771972042967985911679394318093445752962053381763306949492813391770795393793539657096607671575923697226243721005418736098367948085178516503902787022534792014393770323072097499377447521551260794276344010401231819310939091072088994345280793096579534950945867003626395471841344083870403395552117600641081617514224451603530293313299210013178395231756500926988761505408824663071193987468895141106946814442635631656175117282712159849498708026416244363464179626986133254733470215094182745928895504037667830734702707755462591422649808343245541789840707621906962152869327714511211901930318834051895390174021943199727364003820425526910666008027657402940629092949323637682717195400878222281759854166044708014842377455266624546453524496603676674)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece333_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece333_q852_oai
