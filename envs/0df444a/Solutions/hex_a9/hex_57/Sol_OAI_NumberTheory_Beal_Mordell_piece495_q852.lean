-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece495_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:23.753+00:00
-- url     : https://prove2.me/submissions/fe38d7ed-cf4e-491b-815d-fa6523fd4206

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
private theorem piece495_q852_oai : Chunk 22698424048 22705644368 :=
  certify 0x4cb907e289f71fadcbe380bf35b3caf56530b900f0d7fe8e8c57ea914f920700875c0e1506e4af40db658fac8eb0c339a71bcaacd6408a799008b07cde4f6a115ba816226fef6e353a688191f22db0243aacba406020303417d43c8b31e23be5ad206bc05818180bdee83e28ae1c2762288e4818298687cbfb2eece77323491be3dea79a8511413cb63567271b5997b45066eacf2f4c00d41756a75bc25a7300006ffff90007effff927f66f87ea297a4035bcd0242c61e19d2864253f992056aee8c8c5d7bb0a6bdcb02c7867ffccd02187ee181585e5e80f4e63ea17432c09f0e2b03401f749d6080a8f05c217b645cebf0c0c757e3f72f5909e5b38e07269039aec5c6663fb140e623221569bec1e8298e064474143206172cce7140da05ae7469d56125e818d5e65cd3cbbaf22f0c0e965449e8c30baa17e065449e4115a982e7bf0389e4d1fe58341f4261813aeed5fb8a643bebd035285b3c8b840c172010c5d2428a6d38f4f040d131f08504d85806b77e6816c63d9f1415f772770c0a09f05e53594104de80fdf8064d69ca76dcf0c081884ddcdd8e3b97a6280df7719d444ba5deec0c3fccf01c21b962ea6281b31eedd62815f2dc0fa7a24b0a8eaa78b878e005e068f3cffa4ab703f778dd0213e0147925f9a020deecc180a9fba1af80f7540a2b693bd7035965e33c42c30f61158edaac700cce9b4145099b1b7a063f43825cb64e21bcf68311dba5e051d1e1433a43daa68f59b7bc464916ae13ab76cd35402a5459e0c3a4956dff623c7fdc7b0a16a0c30343a7297853a074f2b539c6be242905b0d0cee972552e846b7c14724a1e84c1a6afa604c3467768db5aef22f5a97caa85f1acdf81be38979a3d36fd2b37eb3f20d8acf83bc2b656f496eeda654a9f21812b5e8ab1c7add9032662cfc7bf377571f7ceeb578153655d9129836d799e2f4bf26834d14117f9d45fba66cc0a576439e8622f5c0cb91eea2bc104b6df7af1f28163bb2994934bb4366c1b83e89ad81dc59fb733b61baea3746fca9c97773435f640cf50ab992003b0575fa0303018180a5f8d78fcd0326ac503ed309719da710895f81a355dad92faad03da8db314628db6ff820799b8b3d6bb4c5f33178b41e6bf32f889042627b22d5d62ef3d5f9b9b9b678d5624d503bba2b76050c2d69fb1e34787ed964c7e43140dad00697773d4ddc810007effff700080ffff70acae97b5def3aaa1e52c034c1e51f5510bdd2a2e4810ac615f6d6d496c4c172c09d02523a3906ea40471e680e94234f148090cc3eac90212707eb3c11b2573820119c9cdb35619c7d58c7008f22dfabc803d65f2a381ca2f4cdfa736dc12bec900d99fefbf47efe720399204a6c1a476e4f19aa1ed240d11aedbe62e329e9686059bccba1bd37f3d6d14702e75e38e7996a962e8206db569091b095696e94702aee5c136e143ccb1e2381aacdd5754cf867b33c5039f5a33ab4e88771c82069fe48c3662e7130f4070ec328b094fe479e817554a0e363979648fc030956d960fc08b937e05a8c85c3f0617b11943038365503a37d7918d8207cea5e1334085d1bb025c4a7fb667ca4d8d98a02390219919f1dcd8ac3028ad2f8092ddb77dd818b5cc0d293e1321390c03bc6ae09e3820e8bf042681e26c454b129107b8f787bfe6cba377df7206eb41ab8f569955dfc300a00afce7b370991898a06926350e9178e06c99eea9562e791413b58f3346d6ea6d648cfcf3078f9e06467d234c0e17e6f64398e3bb75f8fe74bbe6d4249f0f0401f869605753462b7e68e02c758d9c808ec4d40cff4ab70f9180b394fa480eb90d76cb347dfcec0a94d73b761004706e86013e944202521779af40d7a1509b021a357a7e017ffbbfa8bbe8c843f03f234b837be98ab58a63803282b9d273e4b3a91dc903f99681e977dc50d7a07d321066c460fa8a3adcb026ac740581db14452ff9200013adfafff13052f40c06020300e4be8c471526443fe9a581e459fae0f7937b3efc0800417fffe7fffb7fff580002800008000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22698424048) (instOfNatNat (nat_lit 22698424048))) (@OfNat.ofNat Nat (nat_lit 22705644368) (instOfNatNat (nat_lit 22705644368))) (@OfNat.ofNat Nat (nat_lit 19156395967126524523828672094732832254185605779985689811472392204068608635133663560726348372525322713374064710351891484269478540054685810249583681607250705516517578081415453696795334102730322635101485578655600922340569317561702246659081407026544894951431192968628122244655858824975575488638718252796390312272175273428295274240351881776779036559895325517808457127887739081072029609245784729180489001884949190891625740175671686304531110010098722792259307174091086495539351112793406473143994545806678460914972568619649688390396167911675026594640816753620327799577323404096664340199500585446379869749221704917930405115098535475607386951260688768258866231179213841554139518019738475538941923511101992412452395020821522943996763386900616837272251386360272407344243797186090725748249201857929932984098159116706905732415330519119653000467488708596098636551002628921117240607228409472032433387161938495561914817515603747536775231652134375992859787405740643741270435928187377953865836010593776029699342677696597824738442366770099162655958172866445135314530960642466112234680905263720523391596296361648942537993706502051618321863736973040620877113191160913860923754197182101207063370925574481235773775785483435183151859797345441922216893072752176175778331361731255540246533665964304544130461365229357627345121456680729039882502108198662200279708051779622358534297228316493391307602490325371548025880848372633417761968904478364687829664845374818721553272458457039047669999063381885661583960119869527617792598309925581614012502648700607495344750542288754403783749282112087493399535269657476971730927902618816821986417486251614718891208483026146010081877106726828777979122327203675552655567131464431270527558703701744517987132098029786863058524799257764586324069848577406263358359800994528649675494612444067612804877836308240169392243633845727994997817436801650406373691516579003933846105144633835769034298782302564917990909784347581023756216851403592772931300124426361377809048616923528282143028841249913598877954989699184222259044011049615882049755182174948052071259980836674864126001577289600491003411456259309276404517720788175580450394905873634283540992832722719897477194401860539914083839033610040620586818741484130222112375474314069031388783652196381075974939905572614759267801738421562862964713395124833435098320064584604565249566132476478792442426637252591845362450454327659249567799600979974465459410858142682098967739320857553252831920362426614836583754439938793547318212969652295309139839227997001924111609363282858179017124274709705121363786936281450574995739879909481772073006604722365039838816655941035844532760919046562583115006775624167808189233070214159528997379760585913998363508911914168410735056204833058376493705145334285169642148583004315987210157099105442693821140961115314169847280956489912332290686578697621035605325660382003775707316338284517043659784324516907751490542144999701748273755536668181229652304453173256433978461775003405752000892733546242082846254860164949256842120757806919452796609406885693195831723694823293373646781498734483425507596353956453520986206627348362514908515091876980578025621882137241452765992307462701877666571921301778923657897598277191772501522224473333407427317333028540243850747522753272620484996056835167906649192464089429712124789206456231025431928819693421129730307030550651855902759771064206147635813586896673548509237819893394043744709328330148737661402722056296397777671833787392141805490764534466045001811456406750887487910455666440264979029773354320527365) (instOfNatNat (nat_lit 19156395967126524523828672094732832254185605779985689811472392204068608635133663560726348372525322713374064710351891484269478540054685810249583681607250705516517578081415453696795334102730322635101485578655600922340569317561702246659081407026544894951431192968628122244655858824975575488638718252796390312272175273428295274240351881776779036559895325517808457127887739081072029609245784729180489001884949190891625740175671686304531110010098722792259307174091086495539351112793406473143994545806678460914972568619649688390396167911675026594640816753620327799577323404096664340199500585446379869749221704917930405115098535475607386951260688768258866231179213841554139518019738475538941923511101992412452395020821522943996763386900616837272251386360272407344243797186090725748249201857929932984098159116706905732415330519119653000467488708596098636551002628921117240607228409472032433387161938495561914817515603747536775231652134375992859787405740643741270435928187377953865836010593776029699342677696597824738442366770099162655958172866445135314530960642466112234680905263720523391596296361648942537993706502051618321863736973040620877113191160913860923754197182101207063370925574481235773775785483435183151859797345441922216893072752176175778331361731255540246533665964304544130461365229357627345121456680729039882502108198662200279708051779622358534297228316493391307602490325371548025880848372633417761968904478364687829664845374818721553272458457039047669999063381885661583960119869527617792598309925581614012502648700607495344750542288754403783749282112087493399535269657476971730927902618816821986417486251614718891208483026146010081877106726828777979122327203675552655567131464431270527558703701744517987132098029786863058524799257764586324069848577406263358359800994528649675494612444067612804877836308240169392243633845727994997817436801650406373691516579003933846105144633835769034298782302564917990909784347581023756216851403592772931300124426361377809048616923528282143028841249913598877954989699184222259044011049615882049755182174948052071259980836674864126001577289600491003411456259309276404517720788175580450394905873634283540992832722719897477194401860539914083839033610040620586818741484130222112375474314069031388783652196381075974939905572614759267801738421562862964713395124833435098320064584604565249566132476478792442426637252591845362450454327659249567799600979974465459410858142682098967739320857553252831920362426614836583754439938793547318212969652295309139839227997001924111609363282858179017124274709705121363786936281450574995739879909481772073006604722365039838816655941035844532760919046562583115006775624167808189233070214159528997379760585913998363508911914168410735056204833058376493705145334285169642148583004315987210157099105442693821140961115314169847280956489912332290686578697621035605325660382003775707316338284517043659784324516907751490542144999701748273755536668181229652304453173256433978461775003405752000892733546242082846254860164949256842120757806919452796609406885693195831723694823293373646781498734483425507596353956453520986206627348362514908515091876980578025621882137241452765992307462701877666571921301778923657897598277191772501522224473333407427317333028540243850747522753272620484996056835167906649192464089429712124789206456231025431928819693421129730307030550651855902759771064206147635813586896673548509237819893394043744709328330148737661402722056296397777671833787392141805490764534466045001811456406750887487910455666440264979029773354320527365)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece495_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece495_q852_oai
