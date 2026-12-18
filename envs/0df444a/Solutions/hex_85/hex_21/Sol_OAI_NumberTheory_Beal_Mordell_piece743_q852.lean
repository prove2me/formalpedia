-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece743_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:51:12.861155+00:00
-- url     : https://prove2.me/submissions/03c3200b-1d9f-4ff8-98b5-7ae75437b903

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
private theorem piece743_q852_oai : Chunk 46608841972 46694980628 :=
  certify 0x167f0e52ff26e2e68e239601846ab0d22608a5b36c700f4c3d4b490295e898a2581f9b3b61cd2eeeecbc1009d3599665c4ccd457238185d56db1c6228c856450218676c42e5af25c4618045598e0c80be3a5bf0c0c063e11c3b8460537e05cfe82299debbd1a1f4700e2ed777ef1d7a147a0196ef2094c5787f240ff3408a6bdf724077c7376068a9a361ba48e69f2274b0200061fffe200061fffd5abc3c8cf590c21dd81f844a242b8b6e4782bb2c0338904cd84bae832391960083116f761d12bd32c3012ee2cf3cdbfb9db804b7bdaabc16b1355cc50308977cc155fc1bd7a01a97d251077540d5b0402872d8630105fa6278604000b3fff9c000abfff87e1d260e3263164f52f24034dcf0cde7c466e85e648039157e60940ca4a490c0f6bccb97504e4c6fce280579828862ad470f2b0c0cf79a2328f77f1357e0183358541abd8b32f4007e801871c8ca583b8601029b0bcea324df6f400f7d7beb25454bb1ee28077865f02155a66d8b0c0800137ffed800127ffead34725152717876d58601ae37ecf276f82a062c7030af5108b145d17910e3802d4cdd76a23ef9ebdb1c0c46c5de28ae52f086080ae44667631a1ac26671c016cb1a8988d0d66d7e280bdeec127e0a19ddc345031c4d55830628a1181e381b118957e2cf3d76a70c0800117ffe8800107ffe5d5064dac10c218fea75960730a68402a9ed570f6fcb0067bc7b488303c85d8049b5d8590901e88f8072c05dc1a17cb11a13bf18600eec3cde52644b6bb13240279650b5f1d09ec8ad8e06d99e039780ca43de15cb01e439c20b7d9245dd81d2465c4fc2c3289addc9002fe0dc29c957e2e092e5805a8dd3de85d5906ec07a0896ecd872cd1f7e034502df93666a33023dc75a36d3b141a7c792017c2ec7fbb68e2c3a0373408000f7ffe28000f7ffea32132df2d8181da6f5be681807d926ec75c594cc101ee124a729b4b01dc8a65801b6e83baacb4373faa8cd020003dfffbe0003dfffce0003dfffda00015fffde000d2000ce000c6000c2000be000ba000b2000ae000de000a71da40adf463f64c7c592063c7d0dcdc080f2a51fcb00f18d3206480afec0a63805ad8797b08a0f8aa1c72c02d63c0622b42cafe1ae48043be8fc4c3ee876bc632c0abcbfe513468ce59322807bf97ab737611733304900b38759503e59c49b759202a875f07b62cd8c0777240d2bd2a6e399221e19124806b0f5e722cc478f5d11c08003a800268003b8002e8001b800138000c800098000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 46608841972) (instOfNatNat (nat_lit 46608841972))) (@OfNat.ofNat Nat (nat_lit 46694980628) (instOfNatNat (nat_lit 46694980628))) (@OfNat.ofNat Nat (nat_lit 44295517910289296001462987209505849407202579223474987578704429544094967716936544877631220049125103014504055359265818437473034857694448536575296270460818706140854295340259339063955789338096273667565886784671753021265399619863056778296712603525502696080205103955201143050865644593495290875352849800575927643883232568927608320066148691590940647348906013405454826493717196149966159779746690949824424238385189501859293835564300207485025572095631734070108982465685644996598104296264736264862452213804958409062394022417817947154777721899959087842324021645741436136245407783957854931484680147710613514120651973253379880326485302064645368518521403194968596295471918113777612111638787561846669553466258471933017243567356636644051692371684108707101008748649893930463897807958263068858574878862234227786722924094569888377313012291947568339734362754963180871160986483119990961187715252900591823503892763400005572664974057272589131638603817442784071001363063553991515740577220846923007182235673273542878069890806382590643173737515053421858550544529112070588470466026787631672418456842502078141462933260755008266708506577070128129235493995149064464783282678685960996163274083305867006672825233934024333209470439315637173685900760068432781563523609679592209695854394481374599233107530670879980341611137008100426129083734719489342200777506832506666349079088215216238993269631171103588955110874552523898911546608090380612382384423735642203403053254723592046077234659430784403055236497536048594419354096069542583701284148709917531046189901336432070362494791840096656101520228023733542127813247947210928213298515789284516610879695801907406866232222536017329651085339727269826786767440741035258282070316563292540846360912795456380247407759775555927353664735165301777817909086588049010869252784309431412006690694333106092765414153439162189521058031917726398705521975273375259752578872137155982581227268306436831687865741851139779760041859024862004703718672125011307344040593414883276753772634993634364455189282966932542780348546142677103188420557468765799575691333658381739506603412682023258341939801694819989388091030336524211421542415813184595967235988720909466985328930951161283268170367428803020020134809436171) (instOfNatNat (nat_lit 44295517910289296001462987209505849407202579223474987578704429544094967716936544877631220049125103014504055359265818437473034857694448536575296270460818706140854295340259339063955789338096273667565886784671753021265399619863056778296712603525502696080205103955201143050865644593495290875352849800575927643883232568927608320066148691590940647348906013405454826493717196149966159779746690949824424238385189501859293835564300207485025572095631734070108982465685644996598104296264736264862452213804958409062394022417817947154777721899959087842324021645741436136245407783957854931484680147710613514120651973253379880326485302064645368518521403194968596295471918113777612111638787561846669553466258471933017243567356636644051692371684108707101008748649893930463897807958263068858574878862234227786722924094569888377313012291947568339734362754963180871160986483119990961187715252900591823503892763400005572664974057272589131638603817442784071001363063553991515740577220846923007182235673273542878069890806382590643173737515053421858550544529112070588470466026787631672418456842502078141462933260755008266708506577070128129235493995149064464783282678685960996163274083305867006672825233934024333209470439315637173685900760068432781563523609679592209695854394481374599233107530670879980341611137008100426129083734719489342200777506832506666349079088215216238993269631171103588955110874552523898911546608090380612382384423735642203403053254723592046077234659430784403055236497536048594419354096069542583701284148709917531046189901336432070362494791840096656101520228023733542127813247947210928213298515789284516610879695801907406866232222536017329651085339727269826786767440741035258282070316563292540846360912795456380247407759775555927353664735165301777817909086588049010869252784309431412006690694333106092765414153439162189521058031917726398705521975273375259752578872137155982581227268306436831687865741851139779760041859024862004703718672125011307344040593414883276753772634993634364455189282966932542780348546142677103188420557468765799575691333658381739506603412682023258341939801694819989388091030336524211421542415813184595967235988720909466985328930951161283268170367428803020020134809436171)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece743_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece743_q852_oai
