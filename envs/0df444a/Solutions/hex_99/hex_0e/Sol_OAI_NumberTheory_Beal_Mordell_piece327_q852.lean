-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece327_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:40.673476+00:00
-- url     : https://prove2.me/submissions/ad5722ef-9e2d-4f90-b264-8dd6049656d8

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
private theorem piece327_q852_oai : Chunk 11437687488 11442250152 :=
  certify 0xe343677ee988c31780c70271b85f44b09132193e3812a082a48d0a7a86f50c0c2f53146f8273d2ee081761f354275361b0f4572c09ec6ea5d417e9edde816ef96bd72e9e72cd1eccd02c387b8610d7ada8f82075ec7ce4f617dca43f03506e60f742f4249d813d1795c47d35fafa051c0c6334d8b8377a6b44ae481baa60e9bb14f533d90c08038ed0bf8f3b01e038e01910196b18186cb08d8cb0195a03437b728705d8892057fdc522819d4feb4cc1340800a98004c9cf244a8df148a74708a680e9c4429c4c9399a800d2c0b8f4f68ab3f34dd74e2800c5b68edb4e1a90cc91c0c2444f64fedbd80ccd8e01c89093bfce36ec6b040b1780edd34c285a7406480122c77c413308b53c1029a4244fbc18811a558a05c13b37f1a93fa6e5f140e06064e80de275fdc7f0f040ce60257afc8e2823e081b6aced0593d4412efc0cd3afcc84be04c5be38e06d62b3f1dc9bf94fa8c703182e53d166ab23ccf8a04a4d7e1d3738bae2bc30320e5219b1e76450e2b258196dd8f772f057aeef71c0801729dac6235f00dff9600c3ccfad7377946c97140800bd80059960c02787ee5ffc69c296068d2ccf8aeb7c41e31d2401f043f656f0fbf3b7e05d82ecfd4e6af1390f140a560a0cfa9b4ea05e81dfb1a5abb98761dcfc09f4617bcf4cf02a82a2819c51fc64ebb2fb502dfe0419fecfce219e1814430a35ce9a14f9f5c50007ab1fea1124a4c858a0541b067df74abd76f31240da5c49747ef17f6ba024813edae7c566f962ed9872c0800c380065d0fbdb21a4c7a7d97e0579e1272c6f01df6ec7240d5ffa1c92556c376758e07cb105dc4c19418bb0219392ffa95f0d64b439206afea5c340fddbb703142d6a5b1d41d1e461802c5aa9658bae7feac1039bdaf64c341ee3f7a072d5f48eede5def336bf340d98756617d0a313b7e05fb70560c1b31ffdbf0318878b3b3748f01a82067f466d3e3a450044c302525769e8bdc9fdee96380d58e3e8af2aa778ef0c0d21d90733f952116c58e0531b62a3074ec49033f240f694d390d3128ecbe081181c07101e021f17c0ecd02609cdc50dc4d6352fa99a0539abbb7779838d1d073340800ca80071bfbe37633a42d479fd1960689ef07427b34552b5d2409112d1397a5dda026228174f0812c35059ab9791c0caaed33a16bc2e0d3e2818e0d758d6042bfb6c1032744befd8bd0fd61263815c29ae0655ccd99570c0c253ff39c6f331254cb9607eb624db1fff9c504634b0200346001f6f06b43de45d57f634859a059747d05c5976f1cecdf3408c97ccb68d13f7f27ce481728da935f596558cc31c07ab97f4b5ed597660e2809b1cf60c8f1fd801c10338df1a8b177ba45f8207a48d05c74b63cc6043018211520ef00395f7a032230654b0a0a2043040800d8800bd7ffe67ffdf80002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11437687488) (instOfNatNat (nat_lit 11437687488))) (@OfNat.ofNat Nat (nat_lit 11442250152) (instOfNatNat (nat_lit 11442250152))) (@OfNat.ofNat Nat (nat_lit 968308666231698068496087140499639918844285250452495370162001703573917624605536113588729321024488700356970394849895577154544617987033692076904960532437297782053727053257003995863663080823138695440472168771913683863616534998550603783265472311549666231780290686867307498660140539029749565375720406541618588543411835100603249800338000434439461421612503193052959148141069728592371213139658313028907500887171885715371132984596443188995782721024645352149111667000829534601941484346245602618163922688953070196883724004009944556542734152443196718266295856931974791423551832022831619448638912449903766935907578223192521944531269257246951548601192571564801249996127651982915336727123124761199478908057151158962175150843767455982891644918506686224036138431579604223087177433630685899989376766558557717534456875392834818679435438423470238585486978584172253646791382392011335690524599593273322872809696692145957511212417846927732796414296494021584469154102839872549698393546471371730888062742227298972586976975762850576292049171390935863557680352296394636790599013656709096821222705452893689645946073308307189862889215598810161391058853600167156164144624826073607436067321480903950095506121640576957750331216379274929538323682965531345156524228944803630007935972344476688789728489377308880447310143923809886818773365309165551799799643531328508138254323004563883958881568318978496849939931217672626038464392471154719132039831956334794680376416664882301922404987429515605343478700741493390089939011682097098777545175665176518962006659503785242192558044430147256746673503476338403946740417675169526055736448453677644428270799756709047721346661534391336273991725546910032750161079425526232101299533822645446449142676373366131394236404016708224077187005784487318308767683425467094388302619655731679809444311100086654511709548945414428479950667572681384663296175559268612302359299812886501327958997789986006532986910541450900536549380609772704585819844613036701550146140752398685542529576802046287386138855869841843322280677033165382077112306707361354185066853707987462368271388919136455300907809473249402571080534606792861224410927422360091537695640742227476454606404263799397608263843877466903768626328066456047663286831545060550654094887792226111476212135686366779480727620195572917600114380856805134659421779658908161660740606460688987573395495523610024873259495949239048450796563670358058305203336733926876918777445444580325902473329177582994080676133429339934436273319643202453506) (instOfNatNat (nat_lit 968308666231698068496087140499639918844285250452495370162001703573917624605536113588729321024488700356970394849895577154544617987033692076904960532437297782053727053257003995863663080823138695440472168771913683863616534998550603783265472311549666231780290686867307498660140539029749565375720406541618588543411835100603249800338000434439461421612503193052959148141069728592371213139658313028907500887171885715371132984596443188995782721024645352149111667000829534601941484346245602618163922688953070196883724004009944556542734152443196718266295856931974791423551832022831619448638912449903766935907578223192521944531269257246951548601192571564801249996127651982915336727123124761199478908057151158962175150843767455982891644918506686224036138431579604223087177433630685899989376766558557717534456875392834818679435438423470238585486978584172253646791382392011335690524599593273322872809696692145957511212417846927732796414296494021584469154102839872549698393546471371730888062742227298972586976975762850576292049171390935863557680352296394636790599013656709096821222705452893689645946073308307189862889215598810161391058853600167156164144624826073607436067321480903950095506121640576957750331216379274929538323682965531345156524228944803630007935972344476688789728489377308880447310143923809886818773365309165551799799643531328508138254323004563883958881568318978496849939931217672626038464392471154719132039831956334794680376416664882301922404987429515605343478700741493390089939011682097098777545175665176518962006659503785242192558044430147256746673503476338403946740417675169526055736448453677644428270799756709047721346661534391336273991725546910032750161079425526232101299533822645446449142676373366131394236404016708224077187005784487318308767683425467094388302619655731679809444311100086654511709548945414428479950667572681384663296175559268612302359299812886501327958997789986006532986910541450900536549380609772704585819844613036701550146140752398685542529576802046287386138855869841843322280677033165382077112306707361354185066853707987462368271388919136455300907809473249402571080534606792861224410927422360091537695640742227476454606404263799397608263843877466903768626328066456047663286831545060550654094887792226111476212135686366779480727620195572917600114380856805134659421779658908161660740606460688987573395495523610024873259495949239048450796563670358058305203336733926876918777445444580325902473329177582994080676133429339934436273319643202453506)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece327_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece327_q852_oai
