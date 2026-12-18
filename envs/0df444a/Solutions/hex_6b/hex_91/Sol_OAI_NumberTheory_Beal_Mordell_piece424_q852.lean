-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece424_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:50.014417+00:00
-- url     : https://prove2.me/submissions/ffabd997-9cc3-4066-94a7-653d87e46777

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
private theorem piece424_q852_oai : Chunk 15486470413 15492321516 :=
  certify 0x27f6d1b5c8dc17c3f5f1c01777dd2d10f74b3e7bf960154b964b83c9056f7164b0179903d5f2e5b94f69b65806ecbdb32cfd3758682b2c06e85c828a650cc05211960703af092f8a85613894cb013ceb9fcd9f52db35d59203fff3bffea4002e3fff1fd3e657d89643961fdbcb005f410d67412b957782e581a60ab7e46dbdb1d6aa32c0e5973c7ef1e86d9f4c19605d5a961c4d696377157cb00cd9133494280430900e5815eb1f8353ecea616ec501f98400dff3fb8d0d4692017e5fe28db6e4f4b1ac7037e57ac70028e8d8f82065a1d3bf5c8c2e8c9db240b7a5d2be262c4f0e45e48189ea7c0336b7546546c902b24250565285f3af4192056c372532782560577c703e9eb02ee3f7e6d0d58a058a1702048bdb0140f140c6089aea72ab53345e28065dd54124629b52ec0d9644b1e056388ea608138e36f20c6afa58a50c03715efec1e7b63dc81dbbd5e8a672abb2518b2c0ad4c32c9d78f1dbde8199e66c92944c6930fc0c6a0e631f90af7375ce6681a0c03a0d2170a1b6aff760749002ee186f57678c303143e7d4422b51ffde18193005f550f752a6630c046a6fb63e1d740d3d86067b6e855010b738a7040cafa70cc83332a955e28077046116e584e0eaa45010bf4a7f975d259b982017002fa79df419c62c30121456af2393fcce5f801908851715d6fdc90c502fc12597229d168625e3816065837dd9035bb600490203e218df23caf2b1663807869a0cf8e9026d81b1c0d71fb11a8c2ae347c6281d20eaf4164cc711a70c00ee84f9a793c84d472281a12654b7c881ac76a8c901cce263b34e18e175f8184d5be87fdd7485dc8c900afbf973a7b13236af8a03e661e1e8de30a9e871408bfeccbef2bf72c06099602ed98e2d640b4093aec7034faf31990749633db1e580ca7bb76d4518843f49f2c08c96cd0972a1981f51196042220c66e6f77d4ee592406bc93da34ad48ed76079e144bd1c28967eb047007ec8955d633592abe3e581c207dfb96a189d02fc02e002c8a42951e057f8e062bee98b1bf2fa6f4be4b01018075e8ed97f07ee3a2d8ecd025ff421a74c32488dcee5811181768de48219cee932c0995b348fdc0e0b9a602481000beffff3000c50000cdc32cee0cd6f0b361372c0a154efe9c87ea43c398e063e28468a2fb1a2511c7030ff796b46133cd1c58a04d62c06538c4794c3430379f63178096c8ce98202c3c1ced203deefe7040bebe67b4e2008c577e07468c5b43591a3fb9cc7031d40476764e4a084fc92030200ee427fea4c1e7c700ddeb29d7c09b9d96b06581161d1e3a7f8e15ed90c902649025703c20c94d9979a065e86f76d1c508cafe72408006580011800698004c7ffef7ffe880004800028000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15486470413) (instOfNatNat (nat_lit 15486470413))) (@OfNat.ofNat Nat (nat_lit 15492321516) (instOfNatNat (nat_lit 15492321516))) (@OfNat.ofNat Nat (nat_lit 5478178626277092968056861004841062867747653172524704649339404674642437976950626259692447621852796395451297841884992133617829918224050948530613449812726878156296737783397593295632044561001496999730027432372137726742815627514042718917721741941443604751867747528045690036433765671013688790055821090460265940923712437415163144178163984582693176728222295416363881254014474675111259168928039935220007484797730091474317230477843309103769767047956907682815903755964938245665989246419109361146829446477887680748469086848976195418676165781257293781577171703564669086393470220249587273443312508982295916357463640184782466809348556482993184929113696697076270663977120017163898799936580195627097877004518215691739994992278656457592380148300010675537661679412343117826183155952736951830210894648494983526869924139574943147821111508807878115159534591224484064709465780263198066135587420202135784354575873272748497187605747273998635200703828598605534498220739318499335184342421640123352073012373168878406258780003327558251166623318016790741122151783401483201192026107437572488247246542809945722012647614850547086980942467166637572886629203111423329117189888703072650602901183960004687876804340318592138095712572069805268151270269953599061788489312726042200130147145508127037875869888724563205635073523279277562371878873140265101896642259824235131705540925039156492195262547910796865560623304734032457643597578560398068980845059738136897959346699810380480738649867842160603742690165244340515032736580741455484389050372661351918179484738802798111552789289252485509817276296877437627784498555054034296031128061569776305696911206171182843542588413386146433634685832104847349464041192690804015901991544266085370411433366659468380051689573827146480684629231184261319825483176021601670566757269101113725653509232034581337333474197510351860769829089576492965267279567112487634034828446311988608935193465982481119374013241366947934108464980012315458416752097459562301693418968767988887239657849940464842626871788187480921693466052479712108219200490820246822337501429395719717737974323226415858872704336678703407300902046257476420995121523044404066873860716649635029386704667175780334790690021256155723459542268714807742901452568883229136119218552558913161688423027477071810497663998298536936996375856824187363436390241742977556501823357881782816512946689994004231998097034247885300960860217232197544312835) (instOfNatNat (nat_lit 5478178626277092968056861004841062867747653172524704649339404674642437976950626259692447621852796395451297841884992133617829918224050948530613449812726878156296737783397593295632044561001496999730027432372137726742815627514042718917721741941443604751867747528045690036433765671013688790055821090460265940923712437415163144178163984582693176728222295416363881254014474675111259168928039935220007484797730091474317230477843309103769767047956907682815903755964938245665989246419109361146829446477887680748469086848976195418676165781257293781577171703564669086393470220249587273443312508982295916357463640184782466809348556482993184929113696697076270663977120017163898799936580195627097877004518215691739994992278656457592380148300010675537661679412343117826183155952736951830210894648494983526869924139574943147821111508807878115159534591224484064709465780263198066135587420202135784354575873272748497187605747273998635200703828598605534498220739318499335184342421640123352073012373168878406258780003327558251166623318016790741122151783401483201192026107437572488247246542809945722012647614850547086980942467166637572886629203111423329117189888703072650602901183960004687876804340318592138095712572069805268151270269953599061788489312726042200130147145508127037875869888724563205635073523279277562371878873140265101896642259824235131705540925039156492195262547910796865560623304734032457643597578560398068980845059738136897959346699810380480738649867842160603742690165244340515032736580741455484389050372661351918179484738802798111552789289252485509817276296877437627784498555054034296031128061569776305696911206171182843542588413386146433634685832104847349464041192690804015901991544266085370411433366659468380051689573827146480684629231184261319825483176021601670566757269101113725653509232034581337333474197510351860769829089576492965267279567112487634034828446311988608935193465982481119374013241366947934108464980012315458416752097459562301693418968767988887239657849940464842626871788187480921693466052479712108219200490820246822337501429395719717737974323226415858872704336678703407300902046257476420995121523044404066873860716649635029386704667175780334790690021256155723459542268714807742901452568883229136119218552558913161688423027477071810497663998298536936996375856824187363436390241742977556501823357881782816512946689994004231998097034247885300960860217232197544312835)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece424_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece424_q852_oai
