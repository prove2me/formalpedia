-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece436_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:27.107038+00:00
-- url     : https://prove2.me/submissions/ac2cdd1b-0454-4d42-8a1a-c03b008e19d8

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
private theorem piece436_q852_oai : Chunk 15530955004 15538172564 :=
  certify 0x24bca2399cb11e1554f92c063e22fa0e4bafc66c4648082e48037a57f3083be72c0990763adf5823573bf648039799c333eb7d65b1f1c05595e56d4f51bd963b8e035f5720f4a4e8a2397140f54503a0452c1992486024a44cbf8dab1359b2c7018b93d5e1991153ba759206fa36438a40b37b305c70200162000a6001b20009dd136d5cc7aa3a5853ca5804167c83444234c9842b2c060601ee489c9e945d104aa9cb01f3484f1323b98f3df8065735bcb65d6a2c823b2c075347bb0ca062f974679607ed7928df8c7447590c701c69abb405990e743152581fa1b76d68d90d843a71c03aceca3c9ca6703d86280599cc990c0d2490816c9007fa51f11299cf663be38096d1f7e0fc8273ba054901724699ca7cf39447863815b2592a4af0fa7a51c500983ab06fef589dd268a03b9e0af212074a7b00f240af9220c6559dbef7608099cde1a2949a75b7771c063acc6975e5d68d6288e058e2a6dbbea9e2ab343016a5c36e9eb2c3b770e380a0c08e3f727c9864871cbe281d8251baf23d462d24c50324daf28e4624c0c798a03fe79020fb7b5051bf1408006f8002580071800224b391f91e73bdbc6c612681a3f7f8fd6170e2b7c6b2c06805345c5ff3135ac9296008635e57112e51063040d885c20936e2d09ed86052debb6e64f0b0a8bf038d7bc330fd11f0239792017ee7b144a45546d1c300ef827c812c323f9ef7e58065f69634631eb9b727b2c00b7a1cd66583cd55d4648093d5a37f93661afb5b1c03f917f87e5cddcf69ce480b72e01f33403454e4c500e54e411b2ca6916f363811c7b00b13f887c8e9c5005d2a52e56363aec2a1812c051a6c9bf9d402b71c0159c05aaeaa26544cb8e04ff01b2f2a5e1b333040da23ed758bf42d17b62804d5bf4422ee602baf0c0c38ea0d0455ba16a1f8e022198a936cb18d9059c70106ddfc2166b40c311a3804a5a7a320ec023be70c03ba22f039598b4c506281d046355f65d734a9f0c0e5c851f8846cff1d1e281c7b40f324952ec30245003fc7eecc95f84960e1811dbab30c62602d3374500e301c7c449e3ea9be180eac96fda7022d04f9c50156a6d5165332b31558a04cd13471880c106f3314035b754908938a16a3e280c712f74c2474512ec05ccfed899139590d962806a73620200860f1ef0c050600cc863c36309a092343012b7952c4896a0481e180c32037c4ec8ed82ec03c0a06e11d63871978600a480e556bddd3b394302001ce00082001d20007807833973f6edfe7848a06e3a77ef6241547153c70238696a91cb26e62bea6580d2722a6e6c4f93d2cbd2c08007480062800158000d80004800028000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15530955004) (instOfNatNat (nat_lit 15530955004))) (@OfNat.ofNat Nat (nat_lit 15538172564) (instOfNatNat (nat_lit 15538172564))) (@OfNat.ofNat Nat (nat_lit 186787855468466124262393784853026712691063533296132475657818072639635362422454122176549992996338069293700372853398142460720090026514445425354413498101265035928963640560844153858977967778149963469253670639673045131657112272177287353550709032176220290663724170889102897766787278989872780263389263131162127139156279947352445172006882330175142112974694515874253549432066948512309696569852053299682631578559921591855814472551245388705794371946804121065098436998982593135487431051540542801160402246356710408200949393359340684082045447385804233843267131686287593532306359022140788761560406142159265878275072273144532440937582587009205799036708192823593392682694257262038303211763055091679088671451872970447629189579985158007487862394197469585022114220862217508338053345345580008923469686204230774304089895563284582493189178268475879623118809315916969401316963006059254568673615468665410231215296977913646504914865053689278109765329729330050908408623391281118876820800826359667399206655030007131119088244508114134786828126445817132629989362980368888473881143280197240869503991490676826931348415691295736786469928497566039870885263643882511615783503532448284833151910577563069387850051582903706742530306695206692142824941482108325185900131402557946678055623183564394903944534926393112170172564326271066629515743407960811982819187386827124677380769018757953529369638528699123300312546044484635578975300550922466577653872766785865395071735832742616285452670121334086678979215318077875252119769054809013872169086397362632947186615645588281083163025999974945334954385761466617840492562017489503804321811196615462734735793391030518057033312069845531627625520952563122037749256920015877034854552896200821390035420646402148621777577588951362010952122250026990558011210770730090140231934925120695884209675705572474522319447844004466771652373759635656403706619431518347368663162808158652174305045251671108134847201476490503674237381961051383500633029801819364171389376393544987077368974678125298353396866570576071619665398720217205256456569932085922466037040537833973859640632507933719597461544196390617846789290801876065308182541891836735498910720729415201772033188064854930505268102468826487339053095080002337748389488189532555726496284906890384289118890098591957510750806533073483100738799256644524280591999405190747438972403715) (instOfNatNat (nat_lit 186787855468466124262393784853026712691063533296132475657818072639635362422454122176549992996338069293700372853398142460720090026514445425354413498101265035928963640560844153858977967778149963469253670639673045131657112272177287353550709032176220290663724170889102897766787278989872780263389263131162127139156279947352445172006882330175142112974694515874253549432066948512309696569852053299682631578559921591855814472551245388705794371946804121065098436998982593135487431051540542801160402246356710408200949393359340684082045447385804233843267131686287593532306359022140788761560406142159265878275072273144532440937582587009205799036708192823593392682694257262038303211763055091679088671451872970447629189579985158007487862394197469585022114220862217508338053345345580008923469686204230774304089895563284582493189178268475879623118809315916969401316963006059254568673615468665410231215296977913646504914865053689278109765329729330050908408623391281118876820800826359667399206655030007131119088244508114134786828126445817132629989362980368888473881143280197240869503991490676826931348415691295736786469928497566039870885263643882511615783503532448284833151910577563069387850051582903706742530306695206692142824941482108325185900131402557946678055623183564394903944534926393112170172564326271066629515743407960811982819187386827124677380769018757953529369638528699123300312546044484635578975300550922466577653872766785865395071735832742616285452670121334086678979215318077875252119769054809013872169086397362632947186615645588281083163025999974945334954385761466617840492562017489503804321811196615462734735793391030518057033312069845531627625520952563122037749256920015877034854552896200821390035420646402148621777577588951362010952122250026990558011210770730090140231934925120695884209675705572474522319447844004466771652373759635656403706619431518347368663162808158652174305045251671108134847201476490503674237381961051383500633029801819364171389376393544987077368974678125298353396866570576071619665398720217205256456569932085922466037040537833973859640632507933719597461544196390617846789290801876065308182541891836735498910720729415201772033188064854930505268102468826487339053095080002337748389488189532555726496284906890384289118890098591957510750806533073483100738799256644524280591999405190747438972403715)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece436_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece436_q852_oai
