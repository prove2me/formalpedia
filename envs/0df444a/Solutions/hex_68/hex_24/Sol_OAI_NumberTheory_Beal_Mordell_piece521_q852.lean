-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece521_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:16.979597+00:00
-- url     : https://prove2.me/submissions/f263c943-79a4-4f73-99c3-83999ddb08d9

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
private theorem piece521_q852_oai : Chunk 23046574712 23124014860 :=
  certify 0xb6ea4a0fc7c681e7f17cb020006a0005f9b5191ed11fbdf99f81f6f71785153500ec271c0c2c4e1744dd75ba1f78e05a01a7a9b8a9142277140d338c5bf4d071f24da6960627c89cbc606113b919cb02001220007655f37908deb8bd127ea5819c782d9dd38f2c806c490025a9adf9b5505368a8a061392b829efe19b89c64b0324a4c3ad33a1613f0b920716068d60edd06843040e286e177a38d0223aa281f917db1cb63ff4a7a74902122532c671111a5df818fe2b2eecca0ee7c0254d020012e0008a5eb9aeec0ee3a606bae58194987b155b6ba770df1c0e9461d5c54f5541823e4818b8c34084e3fd195631c01e302d979009e9b76f8e061892823b1109a53086b340d2250c8c0c048f4d7a596040027400147e7630c446b70fde7040ef5de6129ed85d0e482481ad5d61f91a3a308792d2c0142b9afccc10b64cb860766908d862998755bf0356f77d66833d01b4bf92074121d2babe6f3bed4303060f9b3a724e5178a2a5807a8cb562517165f146490321c4e502c3a2646ae8a0710c4fb14d3380fe1447020014a000b8dfe02bb982db269819920622308c890d859752e72403431671708a21df2ae6481000ad000687f2936db11d974322d32c0c6c3fd597ec835a21289606a06d296f4036b4415140a581d8b7df5ba9af238e07420a7c69f7b72b07f14b036f8fcf759a4890a0892581e3b6c328cf2b0ff592f2c08005a80039afa06c8cee9a9aea4cb9603f580cacc845795063140e0f5e11d6633e93c5799604002f4001ffd83058d6b36916ac0ecb0337a6bc0860b65aeb409204a46bdb777d95ca0f9c70372882144723e33b0623815ad9cc3ef2d005d4bd1c08006280044d247dd813ceb2d32d0c96060408ff0f34a842a99d9340800668004ac6fd51c1cf4d6e3cf7fa681b2ae860c5cd595fd75d2c0b9a30d35ff0c6a42028e040035c0028400384002b687dcbdf37d33c3ad47240800748005c80079800617ffec7ffdd80038800378003680035800358003480033800328003280031800308002f8002f8002e8002d8002c8002c8002b8002a80029800298002880027800268002680025800248002380023800228002180020800208001f8001e8001d8001d8001c800338001a8003c8002f800278001180005800028000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23046574712) (instOfNatNat (nat_lit 23046574712))) (@OfNat.ofNat Nat (nat_lit 23124014860) (instOfNatNat (nat_lit 23124014860))) (@OfNat.ofNat Nat (nat_lit 78940705759888821634206388238271083187443878870982735172797444736595340616225313575340209453541426298573738182161670964264729443970792873625417352710511896821843404861212144487367170990189242514019688028858473298577607141149112216411229151125348549118730142336522432040822042887590377175193867332755145328789053416092984292311303085635534089029493888466867812595809495686219834993745948027300202455714718793652270564166714805403955460875857323053151084176120998759194149129190216425853679083425344351847791929656269499371398089185536464630214804221689584087235677185700638704798564534591088044788202328355198306032200783651967891126580832432556475358549299417501779473062695401158902194500521580226754930434578550126728778520133386126979974282279229464428795961475779787364452554728116885836533359655919883847871875885331616606999405418912185016070387707527683373483542841002636244663934319215760991481052614131045281517723688969554242088599651164911449441465751286270499699786720954842256370227643145872335075919544042768078598094419226268113668935589012923365814184415363650406990578535219508337773677810093582201781208765642685432389964082020215533517933504144579249194958325154788968974758809615472914246830756803872752107347086893534201002860265929032765633388855944434850108834338658778723603133911002552699539450883957717134367028107255761066726259183513276392627907049899143370093418436093729211783799562245669832384205592490436956467192261715447253146538794595264967907481095023177459282828950041404620029385503673659293826932955017693369119886956880817942134995412790509371136257212616761209020840209286249603109859626664238911900466708279960831581008022541849066624757393314959820123106412111795578837294355777577476913381202294075027079159797293202245257054622205922282970558054639493752995679402124158300639138580627842733106307007713042637434846764134757153690042409474505087576322632499566341515047126665297296971705257878358834861904658968301198705955164657891633174806069922955264005) (instOfNatNat (nat_lit 78940705759888821634206388238271083187443878870982735172797444736595340616225313575340209453541426298573738182161670964264729443970792873625417352710511896821843404861212144487367170990189242514019688028858473298577607141149112216411229151125348549118730142336522432040822042887590377175193867332755145328789053416092984292311303085635534089029493888466867812595809495686219834993745948027300202455714718793652270564166714805403955460875857323053151084176120998759194149129190216425853679083425344351847791929656269499371398089185536464630214804221689584087235677185700638704798564534591088044788202328355198306032200783651967891126580832432556475358549299417501779473062695401158902194500521580226754930434578550126728778520133386126979974282279229464428795961475779787364452554728116885836533359655919883847871875885331616606999405418912185016070387707527683373483542841002636244663934319215760991481052614131045281517723688969554242088599651164911449441465751286270499699786720954842256370227643145872335075919544042768078598094419226268113668935589012923365814184415363650406990578535219508337773677810093582201781208765642685432389964082020215533517933504144579249194958325154788968974758809615472914246830756803872752107347086893534201002860265929032765633388855944434850108834338658778723603133911002552699539450883957717134367028107255761066726259183513276392627907049899143370093418436093729211783799562245669832384205592490436956467192261715447253146538794595264967907481095023177459282828950041404620029385503673659293826932955017693369119886956880817942134995412790509371136257212616761209020840209286249603109859626664238911900466708279960831581008022541849066624757393314959820123106412111795578837294355777577476913381202294075027079159797293202245257054622205922282970558054639493752995679402124158300639138580627842733106307007713042637434846764134757153690042409474505087576322632499566341515047126665297296971705257878358834861904658968301198705955164657891633174806069922955264005)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece521_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece521_q852_oai
