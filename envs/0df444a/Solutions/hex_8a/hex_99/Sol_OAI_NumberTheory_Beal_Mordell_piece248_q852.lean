-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece248_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:34.512495+00:00
-- url     : https://prove2.me/submissions/ea5f0e59-de66-435a-9793-2ed58bec9993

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
private theorem piece248_q852_oai : Chunk 7569755152 7570350888 :=
  certify 0x48006419ef4e2209758a06f3c4da696c252f9bf00ee2d3ea48d19063c88a034f40fc4146cb30215c4df55243eb62d98e03b76a1a9da5be02cf403de9eaf19812342dd3cf9e040aba18f90a0b311e655d3d362a1c4d770f9e000692ae27a4adb8b8d1402f63e8e5c0c7f45c805da5d50b3d82410df84ad4c0dffb3f09c7936da704406e4036414e0f54dbcd03575c3fd2aa518c0005bffffce3660fa9816a18a21140d5cacb42ffe868e27649603dfb4e3c5743bf00705240b459d93e1ea6c807468960644c800cccd1a43d83d24078c2722e4b1f2db8535668042ab75aeb4f7ec4979c9020a8bf7da0cca16ced4c9a017c5197a74f84e65f21240ffaacd113c7331ddfa8e04eda8c06ee1f81c5d4924085d546e71f5442e4b58960475df7f8df31cad637470178e322af8912fd118203e6742c20bc03fef0c94b01d42e88ab3f336ad9ef92004d3343de96a2b71171407c08736cdc94ec4ba08188467a3f638d6674391c0e443df5312352f347e01ea7a0a06e488727b147024d53cdd576411cf7e89203694ebebdf010bd6210cb028cfd788bf3ba143fac92004e0e0264fac5293cc3028b3b07aff81c4e23e18060c22ce15090993bbc5018cc85dcdd04a2adb68a045e6409cfcacb7e1834700b3e41259587dd157a023592bfcdc80ab49c94703a32756af5ea237ab218109afea7ae91bff2588c901bc51e8eceda4a9d448a033098b5458947d6f05140dd216a0854bfe5d0662811cb7e5b4f7412c82cd1c0679a73e9ba73213dd2280ea64bdd3eaaef564fc053bfec53b0b17fbc122811ef2aa4d187bb64ec06f5f4ef2e00ca966c8602e2b5102fcb6ae6261140c1b9f5b4a6480c4982281b3ea31c9ea9334c290c061bf5fe879b8bc3598603dbb6019e692668e10407a937409a6722699386060a8e714e7fc3209d4302b425c2a3a1781b4da1807e77a0bd86ba580010c0520f887ba657fa6e03a287558edb09948304082626d6c2bf28bac78606125e3ea63ec283d1040ac42b49e70b2ec436081486021e73f3ef6b3d03e288d8ca11c97247a0464648a8ab86b2647e8134076ae43e163e33924578a680c97ef2774c23012cfc0e10e2051b62f58b5f5696042c044254b5bf269a49cb004078c78ed65b45e7a0396c6ee8dc3df5e23f0302c2299b161a1b47a01cc36895825e76f531d4b0323655b9912413499dbe58198edd58fcf298283d01cc154a026c3da35f0689a062895f705606cdcae3140168ff4ce19887421e800c290e734ef938aec061b545df787cefc760133fd303c851812cf40160b2673a204c9a8008c26e36a9d729dc10c0ed4b44243c869207607d9e8c8328bfd24bf5c700221db6895555b81b1a380e3d25470388bb4dc0751a34c37c1a02476080c0e253be0852c40bd03e47fe395d7df9981f3eb83d30eb397b903ed0730b512c16ece2180ac8e6601b21826951d1c03a22413cb0cf376b4a2804a2637cfb836bc02d0c0eb56b7b7d23f22819c4a1a18a38df2dc034248f2b014eb540a1e2e8814d4992fb53beba38fc1829e336ce7e84ddaa8d02b8005371f48e1fe30fa1a2ba0c8d80b376c28a02079bff732ce3bd674301e0e71cfe419ae6a00470bb45de267f7f88a4b0308bc8ef95b01c533218058341f0c1ba36ca7fe425102ef58defcc33611b7a7e874e2c95ccf3ab0aacd03fc201d4261bf58468201abe7779f60907adf25240381e8ba50e3882522c2b46ae004e7a6fcb22f884a1513ace832c97ae658017365c5227b27b329e9b3c046600f1ef632516dddb2438e237ffbac834300c0dfe92d539061e4528729815a55901242273edbb4161d5bde73acbd748696004b6afe27070f6b3b00da454ff8e8b4a126f8a039a1848ae44f0d3c70403a48f78bbc9e8440de13ba601a61bc1a2e4aced3b800c1800248000780004800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7569755152) (instOfNatNat (nat_lit 7569755152))) (@OfNat.ofNat Nat (nat_lit 7570350888) (instOfNatNat (nat_lit 7570350888))) (@OfNat.ofNat Nat (nat_lit 1109107828031235868832913677219190697312151451535994112876023017930624768424153007211516051293131047588169243869093726653467613543080407702218430447240641825809228383833849278452654995297968214541224173932649590763545772275721509125897835384956889898801900151433707099844444390435854959687910810802871620440630035964528032885285028819146938622863273140246826254171609745207670512303351437456481697970817558859110535301765778923310157782862671267041977474739653621709465482372572957583176423010002970165086868094771649173448574073340131815942769532345406200025232501823943535282879785676606377815646909628864971543208371182331894043524691491140363732724343608182379404087952763835057259782073351356397960704035154899907217417413606058428861560687183354495303452551591133027692929416556515227918234455221629634186352009113232396503071797397789253831653846678066939510539393724823674262491964113017881291287202469395927059850645295579499729849947170826397180284726716618338084119315865529594632343822371748956299447124769142791216215556546086994653149284075151462026860306969635718538312930456268661300058499342579967305353355292347123352067632542583213186055709451781877132889209745325584583468588722188877834535323996477409972672825665343814028220583920304913580503517876032557530549845538837094844855835237645587599266016835329357033962814859033683806019352751742197208296251473210307763159848374055555316144361832452020751846661857728423848355270990625031289630808127996715422323433233187667270428520665116772629021798321517387163780355241300370802703956949079200305714242494664490108867390864071540812506364371515168696238552643204691556274579682531333764626386290969964995182369815379609282602565170946019337060924348538045059403085715639754516609222071787358349534949334999624486105491995021914038316312647399574735641302053186092315330159226125843804248659341298469502984455445060198828858279603612091255543335583708583918266111706794808153966453686740751989065505383993500853055706756962530156154704962891352241105183757226101583180775692470545445287028648926320077597039496608899254252569563478522685695127300175020874132574403004716554713103128171448802699354326418946152492360964594750505223395011939839335600685015805116877941138868210147389597363932742974250858500050106994921381204886725724697309491897788879872993858287994662069586480743539588283399329767549031303299823957113569778178046088364120937868386419954407214334522703222193336635165184972482740302402829419849739500884623913567011130985083188971564415480255883018480858509565229748484445542507645799052374269629367865990669338040220589972136014346867671601249903925290183709160654554185553180731434574634574423118984969665170712221096584691433137025761527606632637431250973666794589098742891983346447199369428848315870147221712560434731372691109690496657570898443536461818005560438048535710324239698920376482335842266611787427561700043573273681234395001259430256060151636804526262392918817142927716503230656658506075174985975380420951254343480755307697544745632956483996547264009800818108312274153403402601299552895866140656575293139707503734987624725298705249379475569166516761088022669236674035289703616454695691454889482404425943981873103039218723151403971837269330953051959408845029960857860913254493074518397223444239368992940951915614766034101227487233) (instOfNatNat (nat_lit 1109107828031235868832913677219190697312151451535994112876023017930624768424153007211516051293131047588169243869093726653467613543080407702218430447240641825809228383833849278452654995297968214541224173932649590763545772275721509125897835384956889898801900151433707099844444390435854959687910810802871620440630035964528032885285028819146938622863273140246826254171609745207670512303351437456481697970817558859110535301765778923310157782862671267041977474739653621709465482372572957583176423010002970165086868094771649173448574073340131815942769532345406200025232501823943535282879785676606377815646909628864971543208371182331894043524691491140363732724343608182379404087952763835057259782073351356397960704035154899907217417413606058428861560687183354495303452551591133027692929416556515227918234455221629634186352009113232396503071797397789253831653846678066939510539393724823674262491964113017881291287202469395927059850645295579499729849947170826397180284726716618338084119315865529594632343822371748956299447124769142791216215556546086994653149284075151462026860306969635718538312930456268661300058499342579967305353355292347123352067632542583213186055709451781877132889209745325584583468588722188877834535323996477409972672825665343814028220583920304913580503517876032557530549845538837094844855835237645587599266016835329357033962814859033683806019352751742197208296251473210307763159848374055555316144361832452020751846661857728423848355270990625031289630808127996715422323433233187667270428520665116772629021798321517387163780355241300370802703956949079200305714242494664490108867390864071540812506364371515168696238552643204691556274579682531333764626386290969964995182369815379609282602565170946019337060924348538045059403085715639754516609222071787358349534949334999624486105491995021914038316312647399574735641302053186092315330159226125843804248659341298469502984455445060198828858279603612091255543335583708583918266111706794808153966453686740751989065505383993500853055706756962530156154704962891352241105183757226101583180775692470545445287028648926320077597039496608899254252569563478522685695127300175020874132574403004716554713103128171448802699354326418946152492360964594750505223395011939839335600685015805116877941138868210147389597363932742974250858500050106994921381204886725724697309491897788879872993858287994662069586480743539588283399329767549031303299823957113569778178046088364120937868386419954407214334522703222193336635165184972482740302402829419849739500884623913567011130985083188971564415480255883018480858509565229748484445542507645799052374269629367865990669338040220589972136014346867671601249903925290183709160654554185553180731434574634574423118984969665170712221096584691433137025761527606632637431250973666794589098742891983346447199369428848315870147221712560434731372691109690496657570898443536461818005560438048535710324239698920376482335842266611787427561700043573273681234395001259430256060151636804526262392918817142927716503230656658506075174985975380420951254343480755307697544745632956483996547264009800818108312274153403402601299552895866140656575293139707503734987624725298705249379475569166516761088022669236674035289703616454695691454889482404425943981873103039218723151403971837269330953051959408845029960857860913254493074518397223444239368992940951915614766034101227487233)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece248_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece248_q852_oai
