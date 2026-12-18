-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece376_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:34.476131+00:00
-- url     : https://prove2.me/submissions/94661c87-50b1-4543-b86f-6edd8ec34b9b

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
private theorem piece376_q852_oai : Chunk 15043848932 15046408452 :=
  certify 0x1ba0a89d8602d749b4860199c89e164adadca3c302e3594ef3bec7722ea181af54ec8acd62535070c0a261c464f35ae5d3e2281a24327a96c6378c141038a7f704ac39631118205bfe0c20b0c942fd89e34f03c536b42ffa07db09f80731f014c6501d16bd0372a1a21728f945def092028454ae70ca33e0e40c3a436778da8936de81a68191afadba10bc6452c0fd30879f52f91d5760544d56ab24438c2bb00e1d28842fb689ac528a067b1b1f5d22f204e409d737e8b5da3cbfde81aa710bcc3c300ea35992c03cdfe5660dfbf8d7606135cac8cbf7612f3f0362e4ab0e2b2955ee6792040ae0b269d64350e408d14f84dd3ecf0c0e080328ac08e437ba37cfc0dca73abaf34043bde80406141aa7a6f2558fc01d7fe3ccc9de8eada0816cb30f4fa4267d08c103a2e00ed798b803b5e1805afcc5fb179e720f41031b9b927e7f695bbd820643856baf4d27b6d39140534cfedb79b55605e80f73dafcfe550f65ecc503783980f7d5bd3dc22181de8f7154475b73fa14502bd448ce2e9634efb78a03b4d25d57a0b8793a9140d4d20c426c32d67958604de3e6b4ba3bbe2641140b7dd326c9877dc61d98e0791cc18d723d16ab8c300ed31ba328a6e3afc48a06685299f58e8f735f314057449213594d8834368e05b7c8ed66a14326bf0403423e37bf11b6792e78e02c1edd5d9c5710721b4703a8c86ea75f78ea94820642b623cd34a658eb314093ae2b68faf525469a8e05dabd470705038361040788cbe99eef6758a7e012f58b7b3eafd4bd5c3007526feeff09f74eae1817b93a7c5716ea01af51c0dfa31f33d798acda98606a7b217cb2684911c4303313c643247d8eefdc63812d837b8f7032045afc0e14a9cbb74e3a6ecb48e06da676a0c43c332b3f00a691ca6ae806e05bb8a04002ebffffc003dbffff8f1885b37fd029e9ac303c8fbf67bfe10bb41223818d29037d33cf58f4a4c9011328eb5ce7cb225dd8a023fcb9c3b47a544ef43032ddc846787e85420820773fbc1d7103607bb040da4923c38d263af80aa481c06a5c9bcfc24466fc09bc7eda5dea02952d3896066b31e27e7d05289f040d387e283d9956b6ae860563bbd6779e569c8091407a96a99878bcf7beb18e0139a8bdc39827b3de84702d9345558f53f7e07369201d86271cb1d1b8fa73140c4ad259debee3f0dca6480a1d492ed70a797fef51c080080800187fff07ffec800017ffff8000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15043848932) (instOfNatNat (nat_lit 15043848932))) (@OfNat.ofNat Nat (nat_lit 15046408452) (instOfNatNat (nat_lit 15046408452))) (@OfNat.ofNat Nat (nat_lit 126110768651200182905687993784397766610316251007142380526232271676219506585043247612311240607490316778681141583366535609066612102627440793022844796306880798279493163301324380778739672578176217500020855118347448287525385269173436683681014510740376348863057792181322445365022345616209330386675295766136432244817203631579478356225840420065135214660815538969380890589497898727507802668311634430376751158544874807222522450802319999168355668932020505896565871586748872138770368750693168385435981179928569714399715994592714600875336875772214059852608452317103644064063715964235745796607184626971861650852844640338397700043821829850330921875276031567706725181715434354914608016905133001045819803614979653758812751690609403982031077266879592760883291687209996809592917847208747191396184614399184642134160410593114827861718673934555562447475171696790476085485390749069185713955607537458684281998429729622438035536272065043165531936284781838193470693951076796633697069685840471041098121284655683087108713827100255180464416521572794415381322872375661999849934155294384330557925486328162220525635788887368092379473326820846849213810119580329082802503200536221680757383589999823583240359976048191248721061596046887237716464115927186841966670861206702901490142221785590556122148412733266524074680118566579486868017545304370709224957538646011442224645626642820692017623807470840863538380685187014113785771502426107231445875505949631614205024050164034823922829665441693090699531590106686749718475804348476418550572217719198091813540664713871774711496408752967361771462820119392578155278918455790080612390617486656424463050644054863838060269673207992927866755817671073586144629678893509326974160165632114895985651402432677181419665732054411554192270429565702069274875300711193072259551976985536075731421636302304180877858358654208250264725212587572421488662753842838145719457739438162099280986392920704205039474987348169599214754125688804825531641099525302258773381127260062971755925075567737929683218027379720189921451072917043222833393732347526948999783311648001216278500698231500188714183684521604017190368967159932232236333957990793609219) (instOfNatNat (nat_lit 126110768651200182905687993784397766610316251007142380526232271676219506585043247612311240607490316778681141583366535609066612102627440793022844796306880798279493163301324380778739672578176217500020855118347448287525385269173436683681014510740376348863057792181322445365022345616209330386675295766136432244817203631579478356225840420065135214660815538969380890589497898727507802668311634430376751158544874807222522450802319999168355668932020505896565871586748872138770368750693168385435981179928569714399715994592714600875336875772214059852608452317103644064063715964235745796607184626971861650852844640338397700043821829850330921875276031567706725181715434354914608016905133001045819803614979653758812751690609403982031077266879592760883291687209996809592917847208747191396184614399184642134160410593114827861718673934555562447475171696790476085485390749069185713955607537458684281998429729622438035536272065043165531936284781838193470693951076796633697069685840471041098121284655683087108713827100255180464416521572794415381322872375661999849934155294384330557925486328162220525635788887368092379473326820846849213810119580329082802503200536221680757383589999823583240359976048191248721061596046887237716464115927186841966670861206702901490142221785590556122148412733266524074680118566579486868017545304370709224957538646011442224645626642820692017623807470840863538380685187014113785771502426107231445875505949631614205024050164034823922829665441693090699531590106686749718475804348476418550572217719198091813540664713871774711496408752967361771462820119392578155278918455790080612390617486656424463050644054863838060269673207992927866755817671073586144629678893509326974160165632114895985651402432677181419665732054411554192270429565702069274875300711193072259551976985536075731421636302304180877858358654208250264725212587572421488662753842838145719457739438162099280986392920704205039474987348169599214754125688804825531641099525302258773381127260062971755925075567737929683218027379720189921451072917043222833393732347526948999783311648001216278500698231500188714183684521604017190368967159932232236333957990793609219)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece376_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece376_q852_oai
