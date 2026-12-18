-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece427_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:16.25773+00:00
-- url     : https://prove2.me/submissions/9a97bb24-8a2d-4a66-8c88-87727e652169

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
private theorem piece427_q852_oai : Chunk 15499721748 15504443436 :=
  certify 0x1c335ef910312ac176075b775bb71b9656463fccd5730f10786922f06591a9852bccc52ecf0412dd8d272b4c01e9b707c3ee2c65d692e8c55a0b30e7565c703b5c9955f63275a7e23b696bee39ba47e7c13d02a93e09ad75709c81790bfa025939a20697dd3228db3ffb6ed0ee2c1b378e967d8e42581c5ee8b044c3a75d6c103061680f24c0f6eb058a0669c386e63a3c17686c7b2e78e3247c07b69cb8e74d88272f60f4a9e2ae3a4de875c0b9ccf09afb13eda79b1f152c7082b2842fc0d4db31f6fb415911983768d5f4f140e0a03a3f3d46bfad2f2401a73b3903b854a8a4b200ec10b28a08251b6ff0181dcbb6efa1a792d530c5033912e6440e8fa5a6dabb33b0c3d3d7f8e39033e93476836d55faee3a74ed002f3fe315ac8149660c59c8555638ff3574dd0df3799db81e07535a8d84c70348450365204a2db56136a06afe7f3887319f2e40b5f63107ac79b2dc81bcc573bd83860d721b1c09431ba9b7b6a0da80a2ba844c6342294ec03b12695787e844f776280aa21c53c3b652b5030169411a3f291c07a005e3a59788e17c87cc3001b8105fd948d837201a5ca693d009d36e4087e54b4da806b369078e01f5562fc3add3352f402dcf45b44998d022df6480c519fd9684aa3303d00e5146222c6ea04f7a026af978cfe34a5e0ad1240cbfbba1a39ce7e99e807e6ff5118909983bd016fcec29fee113cd878a0400033fff5400283fff4545f8f06c50aa19d2b3cb0271290fbe926883d3919207fb420ae26e0e5fcbf0308369bdb29eeda3fe69200ca3cce98d3d2aebec302a98a95b12433e2b3be380d8cbcd3aeb5bae3710c015a7ff9f03390052e081207d1884a2928745c10081dbe7a3eed87f37a063682bd38baf6f573f03ecba88a2321dca49f8a030465f693d9fb850f0401c993789b6c24f6e020300c0b3fbc24a01285d80160083126a22e46efc03679f7437850a8b3c746681cb99d71263291f76fc0358c2ea9e2105b6de808b67730487a35e93c10078fa76e8c7393a4b820400283fff3400283fff1e840514100a0398e0c7240e3637d895b3158f57c64816ffeda72933c67c5c71c0d1f28d9271f4870c8d19601af6fdbe106d633f70402db112c8a0837492c0e481379660f1fb10132dc91c0bf7c5a5ced54d51d76a480c6a59442fc1dfd57e4502c0cb17f9218948954e3818bf7d09c8084dcb3df1c080051800377fff97fff380004800028000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15499721748) (instOfNatNat (nat_lit 15499721748))) (@OfNat.ofNat Nat (nat_lit 15504443436) (instOfNatNat (nat_lit 15504443436))) (@OfNat.ofNat Nat (nat_lit 128726758783561481136074402002607756197218245540388515420408926807484425991194174738619594050097665838422081732165392884160017061218550199645670422243030542082149996188861260392886195461956434283840697690592849335118318759178789395381956660010593236034148839271154210993952917122581178020208388977160165679502191929542606045013155252745738881821753638867028885249255017043319929739091333458428499492302943624002186218895176524533970747070378725561511758309080390786114578418611583503315079732533692536054994064337216764859235242198328694371079844758940797032486586621079951063558365985148617527471261321387378607124855656757696376661523094611709092625617721748389548100357951088172608568351089953802083692173254240505820229798478098284492469926679910331113112039371749553749190188718539241746725271969726190496169363928818765201582582000676112147211147277848833537738851217490238691894449902444678908479844672161296523877586288085543521973694730867601249875142596225643497567432834719759040581474530052457992639394429262120099011250880663409561896333199832679829562607489234108788513436639316842663995213340098608677632010689460480926516347202621668947317684248007109550686509226824591944390688856103032614783380959236175962573782948118912909278350511649549464891543339106289586458172827354298480240814291530384473709918127142388519147589925421061112629552912010081886670208496173819466171689344466650486157659729356037338592898032440098142263181261276132059760905943276598166648884184669630463396950539274420867825124664155879106379353090354600900920429276950568756768532714285674734451876658005657546305685375015076942295838862918255246409731704225372518590409980669761234821002340440141421240717924828514428383813233163972601438735460496369272557824300186968879343220495868923024718067022374710485907058053306623200157940816901587007421671645192417262502998301971257273873769213970677445118534803816623811978676963386859406992644003949110532855831782563135387648471810052328284111769147884872912552859915249736572632527275073063021701490280224393188223628507467088854267499067595830414107155429013426023661618008591695875) (instOfNatNat (nat_lit 128726758783561481136074402002607756197218245540388515420408926807484425991194174738619594050097665838422081732165392884160017061218550199645670422243030542082149996188861260392886195461956434283840697690592849335118318759178789395381956660010593236034148839271154210993952917122581178020208388977160165679502191929542606045013155252745738881821753638867028885249255017043319929739091333458428499492302943624002186218895176524533970747070378725561511758309080390786114578418611583503315079732533692536054994064337216764859235242198328694371079844758940797032486586621079951063558365985148617527471261321387378607124855656757696376661523094611709092625617721748389548100357951088172608568351089953802083692173254240505820229798478098284492469926679910331113112039371749553749190188718539241746725271969726190496169363928818765201582582000676112147211147277848833537738851217490238691894449902444678908479844672161296523877586288085543521973694730867601249875142596225643497567432834719759040581474530052457992639394429262120099011250880663409561896333199832679829562607489234108788513436639316842663995213340098608677632010689460480926516347202621668947317684248007109550686509226824591944390688856103032614783380959236175962573782948118912909278350511649549464891543339106289586458172827354298480240814291530384473709918127142388519147589925421061112629552912010081886670208496173819466171689344466650486157659729356037338592898032440098142263181261276132059760905943276598166648884184669630463396950539274420867825124664155879106379353090354600900920429276950568756768532714285674734451876658005657546305685375015076942295838862918255246409731704225372518590409980669761234821002340440141421240717924828514428383813233163972601438735460496369272557824300186968879343220495868923024718067022374710485907058053306623200157940816901587007421671645192417262502998301971257273873769213970677445118534803816623811978676963386859406992644003949110532855831782563135387648471810052328284111769147884872912552859915249736572632527275073063021701490280224393188223628507467088854267499067595830414107155429013426023661618008591695875)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece427_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece427_q852_oai
