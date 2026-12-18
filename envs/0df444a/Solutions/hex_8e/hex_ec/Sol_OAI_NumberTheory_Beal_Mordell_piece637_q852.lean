-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece637_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:09.694025+00:00
-- url     : https://prove2.me/submissions/4da87e08-c00f-4a3d-9b79-e138be6193fa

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
private theorem piece637_q852_oai : Chunk 34414660808 34430954433 :=
  certify 0x55b6b52dba0438e74a1805ee85f7a83e03b52f71c0ac915da03b466a3aae8e02d69df3e387ce0da1c3009b9a50466181ce35f80127f894346c1c3664101671293e3805833a6a1806588f0708c3e187e3c5015beebb8fe1f3e24e8206922e3ddafae6674bdd2401389b08f39aae619e8145cde74bd5fa1d71c101319f28c474ea40f7a0283014180a0c05060283014180639fe0c5f43113b901e3492bf1acf505a8afa9a017d870591cb682c4917ad935b00fa4d852b88a6997b000570000e499aecb43c90a4c20ab2c02be59cabfb2e1fec31248050df7cdf2531f1447c50066c4bfa5c676599fa8a02e2fc85ab3d74ccd5430015e1a790e8f4df95f8058e147983d225adc0d1022a1831d9865c80610b658fb9265b334100024824375180f799f5d4cee72b6dcb12c03b681a36c16397a8486040018c000371532010ce8e4ce950400559220d2b3bf197dc6481aa3b372db661ec076d1c038a08bc7725d7fd0e18e002e0b24c305026b804300dd163624b1c76c1528a07cacef0614d2e883f514002335a72dd3e647048605930d2abf8e678f3b036fe36ae598424bf7a0216904252f01ac6bf55240c6d6e0d585efe8e76012590f866e3be9b3778cb00bb2db3f1449616adf804a15559dea786ac12d1c0cb0bfbcfe1a266601abaa4f07b0d4620eb47005fbb9416b460eb6f4b2deab803f9771d599cd934fcfb1107b6c2f528aa739a8dad806ba950b153ee64dbf1cf61a6cb91cd09c807c4ccde4d0653932a1c64a9dd00191ce8651b7d3971f81c8d3d55a3b21db294700f0baf81443a55d65d1d1aaa01489b1ba716afd36f54180a0c05060282f0e2f88a49a327439868a017b6c2527a528d5d8893b195b0069492ff76807679d7d000610000ba4f9379db7e75f10c4490020f0eb98b5fb7de1c292031d5d1fa10c0697dec30059ec19d59a335e8df409a019317ff6b9cb4c9af40c028349da33c9837fa28099bdd6256fa230a87450305c258cdb81979b5b8a00a4e25166c617c53b0181a82d3289a23772065e6e08ebc38a723b034449f7df6e415207a07ccc51382a184bae408002f80003f2e7447789dad9e51eb9601ad19cd9ad157e17e55240f727320af8f8c24550a480503cbefd8376ec034100d78898fb97f711c261a5819160c08aea1e7dfaf71c03952c35efb8a9f91e86008f41246a3704edb44300a49301e2564bb27206a921db2b5b105013f004330fd62abb7b3658206744cc02844e09a9bf03929b25a4f7b77a7201c1a3d62505871707040c2d3b4867a438cc30aa481b2b4b1c5fa8c4cc0d745c498f6c177e1e8600e329072aec5e0fed53cb028ae507db4c38e85d807a7d3e97d14b203ac8b14f5c01ccb9ed6a34b665e84c21a4d28d78737019dcaf9be20d52f27a01e87ad8e3536d60535140ce62fdc44ffa98730005d00004c811dc03e8a65227f4c90381c3ab85eee556851492074c0559625f5a874fb140c9dae5b2a7ee589fbe2813d878e3991c4417f4100ee4c1666c063a9be820209786f57eb1b40ec212406073f422fa92b055ce28110f5fac62a8168f3d03fee8c298930bee07a074f0f8362a6c3bcbb03712ce7135d14835d81e829f705c8d93cf1c372c05f968068857a14c17e04001640000c154e655cda3033055470164db2028da02c149619201133d4cbd5739c638d140a78de0f7b9d0496e2a8e06fdd17ddebbb18a42f140d9e07e06988a5c4d208072824b4f7247591c3749034ac8d87042bab7ab2f9200c7445c5ed65322a104018cb8757bcb8ae56a08074b60354ad25259af0c05b8248629d6b95c6c5a481387c9dcc8d262f2a2652c0475484becfa79c97a0a48082d55a3ea7ab4dcec04d9d905e2b3cf39c80d83990de7a1488f3d0053157916b16c579d81faf695709819cb2730c00993b9b8797c11534df54dae0184006f22c1452ae3e8002b8000b800088000080005800038000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34414660808) (instOfNatNat (nat_lit 34414660808))) (@OfNat.ofNat Nat (nat_lit 34430954433) (instOfNatNat (nat_lit 34430954433))) (@OfNat.ofNat Nat (nat_lit 7903902391447185442050392653474106397904343963337224191628305903387647328770539830362857439877519565861880622166255604316716259634975790355686170940557520730789119374312947255153059891521105083189487161075861225511719226828183807692448014663780439309249853110251251644416179160621677334177221581544502408313860419699628604758619269661417236362988587821246608383657214112491403949407892636716712815705795664387118210681623987195295769478548940972933195617117384288137691748024144474118572990519576998109698890516923800470610302303067482885485023527531897074214156383544256985221433651774229190669828873916082058081509810578515463919105072058597222219416781562581835293423847224080960378288352218620329030415868636040417190738386142857829661105431315659665743369459618048503984705628479198892702375720902414246899353604303729359866897437053267874235419947091025228694828503448528676157141174116952791559511268026315902047863788608264869415438659821587532524675163488986106191342449713675667044692827639921097432413592042792655365398981649556961887232396580513980901031779560486312063735591467344604465555821268855082599452154487197744194739142216024557263532948194491325091602851567738470219605503783406594263846951481555164258177138029329800840095018189441674993980383225870481528270546156486234447270425657507583109621305643086310279964278622553281161016165313749444089293299337031636329696628453458909321474976052843836595125081839579419915555087144665360403862409946137900213075089161058727913275849197297842560496387346380039139944847729883554740792196711413849376265221465740166418129293376472340292389925913751187857678116433617868043186945398345297212043937916224539511618163253408876745829730360303246257424709209845491005261320899461380894909641361788951730097881431544892266616202241062693654919696835485155398734699662066785508517636299953919853576876604416278527408175051934568189805933658141852215274306705622178538928095976557437495650875624033321821825867392733937430082355501234138195338810573349229312715434806990925757262289334805266612441851430668761767007894492551893931759417263028088860030524557864968358186093193229238356895072655982912425538276053687389609965035194645401425487437647714874857900766591884788521766022136243654391758679043827817642571397230839289681882768391447959379498822731645489103331361603155959260684925762336534814971056898859520503318051618609910080288246695877739393321161540221264304192131630182775666585670296061255373544915960648519142768925040084485393865120901615626936586845338134244613167528238405592747561623172817310622587380652970396956878498530547676174494177963319797755343241395720313229185054616076355164344369722141301228404776282522747593781193463683305595503304392527370526780415212435403493940517636421490713145552016664205370267341750959875254951295220081946545893073098027366593802814513800302040052968844915552687804713965966611001586187196568870585176519192033688427472600166544596210706614450117837794860246060206998952729899322150295796990774588971390328520022847576322976559799322929388111317179252222179081628010876144987527379154327577856975037359669494290006509113037309022997075663329562554814388664605247636482787393681587622260239396114666888881400645418140275273031436789165808704220206964951171042663721612291505305500445972199699521060879935107888325518260931332922389108343956241915849456798080172040) (instOfNatNat (nat_lit 7903902391447185442050392653474106397904343963337224191628305903387647328770539830362857439877519565861880622166255604316716259634975790355686170940557520730789119374312947255153059891521105083189487161075861225511719226828183807692448014663780439309249853110251251644416179160621677334177221581544502408313860419699628604758619269661417236362988587821246608383657214112491403949407892636716712815705795664387118210681623987195295769478548940972933195617117384288137691748024144474118572990519576998109698890516923800470610302303067482885485023527531897074214156383544256985221433651774229190669828873916082058081509810578515463919105072058597222219416781562581835293423847224080960378288352218620329030415868636040417190738386142857829661105431315659665743369459618048503984705628479198892702375720902414246899353604303729359866897437053267874235419947091025228694828503448528676157141174116952791559511268026315902047863788608264869415438659821587532524675163488986106191342449713675667044692827639921097432413592042792655365398981649556961887232396580513980901031779560486312063735591467344604465555821268855082599452154487197744194739142216024557263532948194491325091602851567738470219605503783406594263846951481555164258177138029329800840095018189441674993980383225870481528270546156486234447270425657507583109621305643086310279964278622553281161016165313749444089293299337031636329696628453458909321474976052843836595125081839579419915555087144665360403862409946137900213075089161058727913275849197297842560496387346380039139944847729883554740792196711413849376265221465740166418129293376472340292389925913751187857678116433617868043186945398345297212043937916224539511618163253408876745829730360303246257424709209845491005261320899461380894909641361788951730097881431544892266616202241062693654919696835485155398734699662066785508517636299953919853576876604416278527408175051934568189805933658141852215274306705622178538928095976557437495650875624033321821825867392733937430082355501234138195338810573349229312715434806990925757262289334805266612441851430668761767007894492551893931759417263028088860030524557864968358186093193229238356895072655982912425538276053687389609965035194645401425487437647714874857900766591884788521766022136243654391758679043827817642571397230839289681882768391447959379498822731645489103331361603155959260684925762336534814971056898859520503318051618609910080288246695877739393321161540221264304192131630182775666585670296061255373544915960648519142768925040084485393865120901615626936586845338134244613167528238405592747561623172817310622587380652970396956878498530547676174494177963319797755343241395720313229185054616076355164344369722141301228404776282522747593781193463683305595503304392527370526780415212435403493940517636421490713145552016664205370267341750959875254951295220081946545893073098027366593802814513800302040052968844915552687804713965966611001586187196568870585176519192033688427472600166544596210706614450117837794860246060206998952729899322150295796990774588971390328520022847576322976559799322929388111317179252222179081628010876144987527379154327577856975037359669494290006509113037309022997075663329562554814388664605247636482787393681587622260239396114666888881400645418140275273031436789165808704220206964951171042663721612291505305500445972199699521060879935107888325518260931332922389108343956241915849456798080172040)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece637_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece637_q852_oai
