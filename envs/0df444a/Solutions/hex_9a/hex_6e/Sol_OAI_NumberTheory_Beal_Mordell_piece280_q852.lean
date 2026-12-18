-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece280_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:43.908485+00:00
-- url     : https://prove2.me/submissions/d218f6d6-ea72-4044-909d-3b849e19ba04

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
private theorem piece280_q852_oai : Chunk 7706935940 7708043608 :=
  certify 0x1293226f10e58c852598e03c0b08124b70daae40afdf5e98af18c433b22c24af703188a2747f10ba54b0e9597c2274aefe492e00e481c24461d545235b4e742840cc405f288ab3a65813b8c94a891c5fc63c103c181e0c0f060049a407051803271b040c0bfcff916ff39eb38604ea4be68ca47500937140b8cf834435b5707351edb66cd4be5dc3f10b37569da5b62c69a2de87a6b409ca1d6c7aec8180e186cdcef032dbecae3bd984bd234f30e6e6819e5be7e18e7e9eddcb9e215fc29aaf3cb1b17d8a1d4abc3bbfc871387060854a555c0c6f187afaecc987dc7e9b87953271d099c7cd035a7d85d571ed19818666901511e9dc10b36914e96898eba26d6d7ad32467962a383384ec1faa488ab23f54004f6c52b1a6567bd581554f834c531970c0209ba00d5290b9a688605e448e5d183f07c18e794fd669f86f2cfa50ad890f51938dad2f98a533de04a7b35f94d502f14610bec4f7e471f68303f1943c2f6f735069e1819966d121d4bf991faa3aa659f34738383ef759fba16ec6d8c1ce82930afb1e5e02c470d90258ba005be098ef71fee603a4a75df08a32f140af82534971739aee6c315aae993bc035f9d7d3fce08007b585adbff4815cdd5dcd5da2045505e4f517eafd3aff8925cd7ffd29c37204d0c25ab57f3f9c3b025c88cacd7bea66a039e331e6c62a070ccdc703a43b77879a78cb32be381bf3e1314caad0deec064c3d3cf4c72c2a4bf8e060259dc4e1f5f2402db240c04d6797ca1f4397606557a092e81f0ce9be4702be913ea512884c57a04e7095b365c42aa3b03ad0e53f36e8f349d819e25057ef69a5c137b49031e6cd6bc74e076fe229204ab6da959594eb301a9e4db73e17cdcc9e1819cb889729f90ca0152c9022e7546ee31a7ffd5f8077d38efd22d843ea5ac902d9e9149dad04b697a0544d512b950407dcf402e878f2b088a59b9e81c61d8f1e945b31aec08ce65d58951f3596462811a16f1b3a49c1a9833f2c05c810f0131685065e80af2a9d90bd5580ef6bc9013ef6692fedd67207463812135f2375c4b208efc09795880372c68aeadc59604e8e69d1203aa8cbb01ae7efc35a8eb5172009d73d6c61ac31ce400300d9875014afc5e80ed90ffb2245b8b57c9f2c0e4feabb281dc236198e4819a67914113654536fc0a9ee0a910a44dca438d960203010181793750dbb4de90a2a2b2c0d59f0ce14058d1af7e06eb82773e1ae10d40091bcb665489dfb7605efeffb3c4eff122bf021ce9a25fa40c04e3a659a01e931dc0ee5bcb1fb5dcb02503ead22bc0516e4dae580f2b5e3e482db0cd0c100af9ce047ac85c8387ae58069260808c1e7de22fc0243808f25ed74ea1e80ed999fe5eb5f85e6fc0296db34e98acdbcd7e05e896a2bb1d5b99f266cb01bfb8815d95779a017219a07a1df75428bc341af40298cc642ea7fe17cc739604533dc1a15f63f646ec7038e49cbf0b57c5f75f80e3c3461cae51e1b1e5d2c02fd56516a4735881a557e419045ada5afc0800307ffea800bd7ffe87bd9d2e3d7f5b7a17164813b62140c57ac57213b1c0b6ff4b8c6ec846d0478e04a6950a102eec6b7e5f3340d67e1063b7a97237aee4809b7d50cf34b7f1b9b1f2c0c6db7a356b353c6a2f8e07ae46f1d0be46f051b3240e08e6e5da1547cffd98e03c0aefaa3ba06451cc7240bac869d118f95da81781e53dd358a9ef8ec72c0457897b457e43b9f06648110df70cb34d797f6fe72c08f262a4d7b276bd87879607000c7db30ee0f8e2bc701b54b3982ecc87e186181538725a1f4de16b2dcf2c044a402f2d4a0164dae2812babe24d5074aa3130c0f51db6a90a85b20d60812f92bbdb547a9bf71cb2c01b62f5bde46d641c178e04ca0accbb4a641577040800bf800967fff37ffef80002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7706935940) (instOfNatNat (nat_lit 7706935940))) (@OfNat.ofNat Nat (nat_lit 7708043608) (instOfNatNat (nat_lit 7708043608))) (@OfNat.ofNat Nat (nat_lit 55105555855045344171098835123666940579637241948972590001161810008726225099394619457430822384027087040776711047034315749073299705984435826965006078964551281014299009870913302058958373903201295779633007546091170554103568936838161038676296719047430849567449123370968223855021747463185038037699240239719974612353906410607590429063035734294371641348022685729060235171509481050917703156033467697237575293939630158776416555190616142310325904636530675844844340342918744167591469417186372631446361405093983719933617807901154747323769307831389556310092777895562899330079244895904117470378483396802947567375346254190411118503546890571483968589674912348068922326232495998245295851929370213789341223912890841927818507325055236335558053645350862914791648362527602552004954355562203609817847786982377993976161290336579515496810901887591703680139256476425719271230611380854031960993748367826158017384233895005237355665011420186756211299733239521736740627583390869562550929416409384708417981365276971645342504768693533330156513743099221800878417819553678930594531591065715998202372097877088821395554270593586022563934076842507506761891497574358048319972491916458927286685195299044213352876144050875407191445394428887822713661276718285179260157023181678565152813311614620507011547323564927059392268046106784429953488868445124478603018865670530007219403568457117054496273856774203088273696007295746395740625129250825038762274873851453309986343818264692321018135797597391655796475830441489746411434740551285233763424802615298725185457473894912867908942037467770417272543929866623384610444601533251426526990558722548779515931873083979016234455179519381661340404553537460314021120813919998919453288375688027144497049100762979900150951439012598238325458764832155936014892792689546414711458796113997016456881304605610667979929707158858525396603622304665808905292121621228870825739984423224726060519598319178802487380020550438680995848679741645618841155383194464627230164507906946293915392234074391681888761796432266875732728472113218547683286549585614949749925219910235354524542861881523871803422562247643386011280725131270855739590286383080088206446488348112511208097997457796968105418591553078970063836157399209989850853160969949753896040591472478613924573189324640065813709536118218443177151688584356444576948363328980811098476894877463467012455606050532156157919232628155040126206639816634612566510178496518015101071705256752858962909656990875020402926963075130977284362132315674497953973099627658691181119843571959828822670630217085952677003886740200658111016368823732472547968424745368847022684314155894933703097074269695590525318615000021380613854307385559441324755611418846886304166605058103196277797643418020433670765661724673512032045210169108110139849163707477550387779977079534070015811610717011112964667478577712743162467377144912722587435500642279172178168786841824304669249834898084187050898483716619525767356022267438106992084857645215675967034105237985933757649702831407604218462789062501218831462135519849381490292378934235773248087584441582014962429697648083535286106343652057676386170686777650100208131954261017125038043857077922585026233939386390756219188373097144530310137357186802236192301340651031120423893862782177013750199333253228031518481600386995201120139391513718932958587612049499844247553) (instOfNatNat (nat_lit 55105555855045344171098835123666940579637241948972590001161810008726225099394619457430822384027087040776711047034315749073299705984435826965006078964551281014299009870913302058958373903201295779633007546091170554103568936838161038676296719047430849567449123370968223855021747463185038037699240239719974612353906410607590429063035734294371641348022685729060235171509481050917703156033467697237575293939630158776416555190616142310325904636530675844844340342918744167591469417186372631446361405093983719933617807901154747323769307831389556310092777895562899330079244895904117470378483396802947567375346254190411118503546890571483968589674912348068922326232495998245295851929370213789341223912890841927818507325055236335558053645350862914791648362527602552004954355562203609817847786982377993976161290336579515496810901887591703680139256476425719271230611380854031960993748367826158017384233895005237355665011420186756211299733239521736740627583390869562550929416409384708417981365276971645342504768693533330156513743099221800878417819553678930594531591065715998202372097877088821395554270593586022563934076842507506761891497574358048319972491916458927286685195299044213352876144050875407191445394428887822713661276718285179260157023181678565152813311614620507011547323564927059392268046106784429953488868445124478603018865670530007219403568457117054496273856774203088273696007295746395740625129250825038762274873851453309986343818264692321018135797597391655796475830441489746411434740551285233763424802615298725185457473894912867908942037467770417272543929866623384610444601533251426526990558722548779515931873083979016234455179519381661340404553537460314021120813919998919453288375688027144497049100762979900150951439012598238325458764832155936014892792689546414711458796113997016456881304605610667979929707158858525396603622304665808905292121621228870825739984423224726060519598319178802487380020550438680995848679741645618841155383194464627230164507906946293915392234074391681888761796432266875732728472113218547683286549585614949749925219910235354524542861881523871803422562247643386011280725131270855739590286383080088206446488348112511208097997457796968105418591553078970063836157399209989850853160969949753896040591472478613924573189324640065813709536118218443177151688584356444576948363328980811098476894877463467012455606050532156157919232628155040126206639816634612566510178496518015101071705256752858962909656990875020402926963075130977284362132315674497953973099627658691181119843571959828822670630217085952677003886740200658111016368823732472547968424745368847022684314155894933703097074269695590525318615000021380613854307385559441324755611418846886304166605058103196277797643418020433670765661724673512032045210169108110139849163707477550387779977079534070015811610717011112964667478577712743162467377144912722587435500642279172178168786841824304669249834898084187050898483716619525767356022267438106992084857645215675967034105237985933757649702831407604218462789062501218831462135519849381490292378934235773248087584441582014962429697648083535286106343652057676386170686777650100208131954261017125038043857077922585026233939386390756219188373097144530310137357186802236192301340651031120423893862782177013750199333253228031518481600386995201120139391513718932958587612049499844247553)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece280_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece280_q852_oai
