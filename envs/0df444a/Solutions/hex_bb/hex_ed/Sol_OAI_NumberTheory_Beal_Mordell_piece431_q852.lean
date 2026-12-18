-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece431_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:21.0404+00:00
-- url     : https://prove2.me/submissions/54b39081-eacd-4b1a-b9d9-f9efca4c1d75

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
private theorem piece431_q852_oai : Chunk 15514057236 15516563936 :=
  certify 0xb446ef5dc2e1988f3f00d9a866bcf39e3d2288a01888a013901b7bab6ef2409dd432dccc19d83ecd8e042d76a54207827b700d4869534aba919a1c8a0245e8f7c927abeac3c3026b648c196dda84ad8204a0a7dc4b36359be7040576bd63241b2c6106080d6999ea72509f06ec059ac06f4a6a5d90a95e481b5773b60ba9804aec06707903cf59379a806cfa5caa5ea3d7d670c0d32613ecde9d890ace8e6807fc162e3f675280151093fb6c05b594a95901775a7f88103989a0a8fadc01eb34827113ca487363afa604cd2f5389f696c3b1d96898e4e7213acfe281df74e0bc856f56aec05b51b8cc796efd765a466806f6dc8095184b4b90112fcee12888949e2f4e58070c5a40d2f93b0d5e54a5105229e3a0e7e380e134b01b1e4f4c86fc02c2d6e050ede7069dd89606e336406ca931e86c11be4ce868e860803d2e589dd31ffdd6dd1cd004e46635a04d59e0f4b962774c7ff75b747340810b04f8c0bf5d98532c8a26a19853f3147014dd8a4198a7e15f1a18061a77ea9214a49e9d600b4c01f2d0822f3755d0eb4d02d1b77205b8442a53007cb4208bcdd56a6bd58d4e2c1a250bd0014b26f311c002b40000c00303ffff60d4fcf51c0b67654283340f45a3f9b26874970d860627cb23513e25eaee4f240c939e7b40023640f2139600550cd9f7b2fd69e7032403c9ae11e148e8b60a679606e6689bbdd5b1280195240680b3511a769032952e481bbfe7100bdf9869ec10183b06c8193a64fa9e592010771d95a114853855c700005b7d805c6173f7f23807902f7f80606056bd00cd63e7fb5b5441fd7e3802604e2df4bc19fa67c502c18089cca241a65d81b3523d27173193c90c50366b39a784928b6a0699b07cb958293350c30142c9912b884bbaf3e181adb195a489870603b0c05e38eefea0101ea57e009303fee8851a124bf01ee31ea497b8723dd811dc53c491b5d607efc0a78577942f936359f860573cc89ef40ced69dfc7036cbc3ae0d1a10097a038b785fb25e5e685b040b449bbb97809fb45e80b9ea03956c5d3db210c90040849c1216e0bf5d8130e02afda4960cc076eef2cde4104725f6648172738511926bec672b1c01bad66ac420e1f5c80b5e1f5c6208c4c0ecc5014e7d868220681b707a2ec46d801c3c3993d6af34b8f825f4515cfcc3d14c61809c6dac43652420fe94378d50032d7b2b9309577a0f8de6d1c2d8f5b6e0c901211d8b14a93ed31d8983a202116acac813ab3d8005e80013800037ffff80004800028000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15514057236) (instOfNatNat (nat_lit 15514057236))) (@OfNat.ofNat Nat (nat_lit 15516563936) (instOfNatNat (nat_lit 15516563936))) (@OfNat.ofNat Nat (nat_lit 5955371881616442377448386880073541727256206292074286993384874534103240039468262800494341418884517714541317059326824654975320318991081965521026433253290559564763066764215065159827955136161104458062698267061399472358833617695949250822345180780736728875320157892997600904682089214573566284019425303871966379387345739914902531067882939858870861090561014132703614584242436255330973730945089818942748802241342638749788029202701975063008270059510377655677668294020855187547146917097583869551526820811567091359544752334113286352874285708714913997637059610520876801743189664226294484325200827508715301832395377369825653804102368898278098341008511326382589208013229136831167497595724883114810631011361743945714833333954957407271715413244518753609005858212477376548410228717562439796595992048314047707998992422921113924707214806584158040917893300906135916499906948981191802948954066316020636159463034199483042250688984020616347438532334483470662136442488313037280785967093600976568447332009159801729314113186831488870458179696377056467795495763252346392827640613446476540520871694014187671738755170863994411691356708354228493441734655735696152140836040914088332290704630911876615576819752634991530510161222749998387980396385427902447480041695386012479396572279372413182693956140525636745222457263430557820251511973634045404178431799707646174174725830853089374231250385688917762836730223765284329561023730738010342196234689700446851116797930457415249367239714735315595168798436855664699267008742814622257429298331352454392313204016518860344114461208394541951214710061114544445706938870937326764960990049733491987703323382727988647577088909222692777420999575986165146948194590286503031034508249690227198435602927795282702463849375377566133044331173873101625142447942641143613146341463233608789782160824735213419827108436214191351004236333750133027676023510050520635603570693121603804040482869305909196582480838489178675085545236758912516291317833418318000254047941305669465501679721339633255749046050214757819856818249047883479978856784041204153064106850067307140841131990256126662332925294957445157998319743611844182375775259549803595338815432180926491720662718042368810329793614117038172359394051518404675239939) (instOfNatNat (nat_lit 5955371881616442377448386880073541727256206292074286993384874534103240039468262800494341418884517714541317059326824654975320318991081965521026433253290559564763066764215065159827955136161104458062698267061399472358833617695949250822345180780736728875320157892997600904682089214573566284019425303871966379387345739914902531067882939858870861090561014132703614584242436255330973730945089818942748802241342638749788029202701975063008270059510377655677668294020855187547146917097583869551526820811567091359544752334113286352874285708714913997637059610520876801743189664226294484325200827508715301832395377369825653804102368898278098341008511326382589208013229136831167497595724883114810631011361743945714833333954957407271715413244518753609005858212477376548410228717562439796595992048314047707998992422921113924707214806584158040917893300906135916499906948981191802948954066316020636159463034199483042250688984020616347438532334483470662136442488313037280785967093600976568447332009159801729314113186831488870458179696377056467795495763252346392827640613446476540520871694014187671738755170863994411691356708354228493441734655735696152140836040914088332290704630911876615576819752634991530510161222749998387980396385427902447480041695386012479396572279372413182693956140525636745222457263430557820251511973634045404178431799707646174174725830853089374231250385688917762836730223765284329561023730738010342196234689700446851116797930457415249367239714735315595168798436855664699267008742814622257429298331352454392313204016518860344114461208394541951214710061114544445706938870937326764960990049733491987703323382727988647577088909222692777420999575986165146948194590286503031034508249690227198435602927795282702463849375377566133044331173873101625142447942641143613146341463233608789782160824735213419827108436214191351004236333750133027676023510050520635603570693121603804040482869305909196582480838489178675085545236758912516291317833418318000254047941305669465501679721339633255749046050214757819856818249047883479978856784041204153064106850067307140841131990256126662332925294957445157998319743611844182375775259549803595338815432180926491720662718042368810329793614117038172359394051518404675239939)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece431_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece431_q852_oai
