-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece223_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:34.024372+00:00
-- url     : https://prove2.me/submissions/8ea3d421-66f0-4fc7-bdb2-22c2f937e31e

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
private theorem piece223_q852_oai : Chunk 7557238408 7557802332 :=
  certify 0xfe2c86334f15a94f4c300cc44c954e0432417a074c1e37853cd1b2f10409c20405ff40a76b4a0814e750fee645f2ccf6c5031b01ff07bc0a0e9e820409a20acef5010801040a71d328a691ae85728602ed7400730eb9cce40b4a162f75bbd9e99e8111740d29d53dbac3c1011a4196ef96d6b2adf8126becaf007c47f802bf4d018640cc5770760659f80f5e74efb3c5ddede3792c05f6b2523386a8351e81c59d6673fab27b2cfc090c5da9f8e1096d07e0433c2dfd3aba97f99bf240c340601fa7a5a94c7e01f4b8a137c30ee404cf240e1d4156bdcb49ce1e80439c5d5d6880935031ed71d6ab05751b803c97c1d555b7613901a31105cc6282649c29c06981d5aeadccec7b8c0ebfd3c4adb3e17cdd8a686030629015b2e6ba796b6e8956408530460c868af29c7c4df664db1fe6db502bd90b18f7f403c2becea780bf5e224d8d9e3b8f30d2c0d061ec9856a9766de8d4f23a09d73b906a29240645086e98a7999f79f39b4ae05211df32bba3e32fac58b3b4798acce17d7a5811d94f95bd0e6055bd01852ac5d7d6d5168389b48aa06192909cb89a62d3cc7d4f8f08c0604fade648137cfd6db13615676fc05aeea9330db338965bf35a607282affee9093b2e6cc9a5137569e247882029926087cbef382a29c4b02d4d4b6d3fa13869b5c60986624ac70be249b340c4629025fba10f84a8605defb769a6bc475792da4b5790a97fa36bec3d80c522d2c0639e459b59f51e3e1f3c0b03b2661fe89e65b507a3b117d8afadf6247030256044b175c3be7d2327ce2f93d0c534890f7235f2a55951022bde65fe0b20c9e0474e716fd2e18c378845b27cfffe93e39e8e06436a4fac5f766d372ed3702b4a2895326f30562f088b55028da579a1788c9977ea1129bb0e3e148049c903175672d988b406a062ec2037fe7c526a0d3e146e686a0bf56daa998b277756a950995e89ea681eb7bed103175672d988b4069decaa6c71b07709bfaec703f645e96c862d14b7a05f26a0ffa3f5b75486f5c5adb9ec6d618e6994384be962858a4a7c232d23ec9ba0665e55c0e34d3ce9d232665f6627fbb5cf8762da0cd9340ba707d760c74e5ed7e594a72281c41ceaafe05ebd7674b18f3f541a32e5d6e2362332b8192dc0fabb3f2c8dbedc841bdbcad205a815285e15df05e928f011c0c13d00d18367cdc2a39eb80b79c6777bbc6d2d0c2963a8a98bdf9b353e335f1b9e1880b204fdbec3c509410d3fb0708ff9f89432611a8e0702b50ecbb25e7370300b932b8a4d45a5d81ae0e251d299cf52ec0deae644c4b02849c8003535b46d154035000cfd33a9bcf6bab0c8a078c8356fabc6b3a3b03682260b2a424c31d81c78b98d8126aeedc0e2404f6aa437f871e817ab2cafbbba057b0fd1c0a8a2936f05d6e069e804f1dcd7c4316362664502cb542eae6cb75a51f814ac2ca7e7e8bb34bd0207fa73de2f2cd7e5f80bd133a276c2f20f3d0168f81b021c9729c1659201e7084b572c22c36f4047d05efa7fbfc1a8153682fe34e980cc07493e2cacb0f812b7e04ccc189acd52558fbf033fd5e5d2eed5c52fb492061475c29d63a61f8f404c675be797afed1685a96011ab316b94a9d61f3f0395cec4c5aad12a65f800ac0a6febc718539036889ae933fdec4756e6580509243e0d9ecd04bd00ba2249f179a23c6d8ea581f0517c087104eba2fc09ad10e6cce14ea2c2081243d40c641a3e733d0069fd6b884189a78df801c703d80467f3126fc06871299ead2b3ce1862480ef194e178a0a4ccc4103984305431e340c4df80e445671383b3924e4101d00ad66d840e1227a069b0a3452f6c8003824701a6a9ebd740323e28820400473ffffa0ee935f635fd004f4bcb01e8600db75d215034f4f9a063d16bab2a0066b7ca32409837417d2e1053df7a39604a7a67721ecf462dad3240e3e9fccd5bb81143358e0482aabeaebc54a7bceecb0352344a98a780c1f9d99206e99b5e097fc73324c724057886f7996f41596a16481114c8d88dea228e1c5c901dd4f26103792195a4d9203f12f5be47bf8465d45240800d5800ae7fff27ffef800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7557238408) (instOfNatNat (nat_lit 7557238408))) (@OfNat.ofNat Nat (nat_lit 7557802332) (instOfNatNat (nat_lit 7557802332))) (@OfNat.ofNat Nat (nat_lit 117576183306534058151620254612571278859362917355735785375210081016553667400399633620107865647454958264617237132010481602267969910300898221831698149684295432386695319893187557130377213038311640787717262619636228773872585534753916439444013115098254325604970317061172607482924158633775847367649677013181323329680324876163030899927823799550649870425575173687534387235085924116069506020260326002741127590947029055340621255319063146148263384963048097439300780933104730240172494228886861580937495753317007111749520581646598190240462510650931024587502600082641038236853653247832537119782718178442175422066165748830794863883268977149289426986919061810190224814542450406779413521744313124775372143270142801405916857591002010669997876582579526311729094547287543472910496535399594355986309349138459674208655047034202781079186732221727111177629551988607741126626960240675563270322584976282332116231402131135388905627044540476396975845691850555476296945009367090719269742790472514655837467627726995678000371761474349054391996365557817048843996564003220048148348291929570465904513500685636568154450462967964955321298058324067658654538920121621284551200046612332659097894623695696119776381076436254003786443376235673685532445679378042082335103820546467476247733729980886372708141858971345767126145255626531525527603417752346915444674400561909340308794369644969038038682027504736285424387696866416013100344816209673036128694237922197138947817501917954179391706214709353599123929105096987469292914579158357928270007583276699028931311037942058467607241892914921206541774309556281214122057516521675416371809531487270177628404452732564984563353006491813662027265848543440709065661431008094431973129104526950452202977312088359332838687205761269398223794327287458514495054928947942709663699535965441475865057458025971764287289658016868450960343316151693883594921178364046871734658578112880614028893051205900002306968166800736681243468205230830095990917222008063869283247056521635258981465375525059861681542697307801531402723536692185999751337599354359351436270328556740871695133513501034096864462234814451055479337498579782112371248123007330478046850647982881226196606466026038698713007639148159855121500352186138128452942409058240982470755845720037087654811542443921318010628088752332979680350632391544463599089312743773328725226620088481783325508974396077901125845190640405018412849584559096054009658064059174804711312202709885094902760120902049768032571155754899265215671273333932694465928293241602251868496653299264362872502012952734736582046423653394834902061698163086807348888600129520172364887696624447772215637085216354862033541380011164036641850727130646255172000508351125197229007028575871907559351968046345298112038649216218539200009785520298720892943959787837338140634529421579573556931023112489858641541467811581556338577663405556811464500764328954652153724152842562481049373152687293994874245450964588432125446362319247705465073772477001750311841800904268335639183015797541976650448125642005794746505576221364480222023714046647317378690189234335477090288021028836192147397704704035618460408080163138388765140806632850976569404099410923518363426400351870225162287240598259527302261695185494522553772894775363793858027124553643685306757151837106734161696014794746113874698099343607820795083912080738739405898357682364666030714998500368281762723689925410366190603032691829283482247858553975871256559448167343946632742027447065102558365679704322625166671975600866165910956483109926093074818463151523595508750861401402536735575361862991944575859999989117263390417889417178104146130640646075660581208065) (instOfNatNat (nat_lit 117576183306534058151620254612571278859362917355735785375210081016553667400399633620107865647454958264617237132010481602267969910300898221831698149684295432386695319893187557130377213038311640787717262619636228773872585534753916439444013115098254325604970317061172607482924158633775847367649677013181323329680324876163030899927823799550649870425575173687534387235085924116069506020260326002741127590947029055340621255319063146148263384963048097439300780933104730240172494228886861580937495753317007111749520581646598190240462510650931024587502600082641038236853653247832537119782718178442175422066165748830794863883268977149289426986919061810190224814542450406779413521744313124775372143270142801405916857591002010669997876582579526311729094547287543472910496535399594355986309349138459674208655047034202781079186732221727111177629551988607741126626960240675563270322584976282332116231402131135388905627044540476396975845691850555476296945009367090719269742790472514655837467627726995678000371761474349054391996365557817048843996564003220048148348291929570465904513500685636568154450462967964955321298058324067658654538920121621284551200046612332659097894623695696119776381076436254003786443376235673685532445679378042082335103820546467476247733729980886372708141858971345767126145255626531525527603417752346915444674400561909340308794369644969038038682027504736285424387696866416013100344816209673036128694237922197138947817501917954179391706214709353599123929105096987469292914579158357928270007583276699028931311037942058467607241892914921206541774309556281214122057516521675416371809531487270177628404452732564984563353006491813662027265848543440709065661431008094431973129104526950452202977312088359332838687205761269398223794327287458514495054928947942709663699535965441475865057458025971764287289658016868450960343316151693883594921178364046871734658578112880614028893051205900002306968166800736681243468205230830095990917222008063869283247056521635258981465375525059861681542697307801531402723536692185999751337599354359351436270328556740871695133513501034096864462234814451055479337498579782112371248123007330478046850647982881226196606466026038698713007639148159855121500352186138128452942409058240982470755845720037087654811542443921318010628088752332979680350632391544463599089312743773328725226620088481783325508974396077901125845190640405018412849584559096054009658064059174804711312202709885094902760120902049768032571155754899265215671273333932694465928293241602251868496653299264362872502012952734736582046423653394834902061698163086807348888600129520172364887696624447772215637085216354862033541380011164036641850727130646255172000508351125197229007028575871907559351968046345298112038649216218539200009785520298720892943959787837338140634529421579573556931023112489858641541467811581556338577663405556811464500764328954652153724152842562481049373152687293994874245450964588432125446362319247705465073772477001750311841800904268335639183015797541976650448125642005794746505576221364480222023714046647317378690189234335477090288021028836192147397704704035618460408080163138388765140806632850976569404099410923518363426400351870225162287240598259527302261695185494522553772894775363793858027124553643685306757151837106734161696014794746113874698099343607820795083912080738739405898357682364666030714998500368281762723689925410366190603032691829283482247858553975871256559448167343946632742027447065102558365679704322625166671975600866165910956483109926093074818463151523595508750861401402536735575361862991944575859999989117263390417889417178104146130640646075660581208065)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece223_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece223_q852_oai
