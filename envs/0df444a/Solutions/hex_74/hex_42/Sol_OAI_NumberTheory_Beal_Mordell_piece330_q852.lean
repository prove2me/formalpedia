-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece330_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:45.524997+00:00
-- url     : https://prove2.me/submissions/bde1b0d5-2dae-4781-b5e1-948b35cd518f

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
private theorem piece330_q852_oai : Chunk 11447584788 11450193960 :=
  certify 0x305399d9be50a2a2b0c501ecb337f7db26b40d8204aae0c38db7985b039140c4f9d8fdad691e9bce28109d3e923b5c9cf71ed1c0d823a6a741ee423fa62815527fc8eba66bc60ef1c030282353a60292c4e78e01ab7a2dbed3132e51a470298774b027b58ca1aee38071ca420689f24f7afc08001c7ffed6abf7774d66533526899600373e87655809793f7b24018d856aa6696b27b8e281628c2b3f5d6c1fdebe4900db48bd7b2f97e7dca181323df0869d51facf1f1c07d6e865bb5fb806918605b7f5bac9a26dfc9bf140bb9bc5d83739ad85f860039787c96acf7b59c3c7017630b2b318ddcc3045202aa06ce7d5fb5eed90fbafbc9e4e5c4045f5e198201822de95959424acd3140d36ca5537e50d16e01ce51ae9084fe737022a38cffcf8cb562c74920287d48b7c2a16940bf03a49bf5ecfcf13527a04aa0c314e4ea0e797040debed26a9f251a35386079a30b8798178bb703025a30aa943ffe60c8a01dcf7112249767a29f140f4286e3b00593a390e280f14272ce7a4624d9bf490356e64e18cbcb3bf5aa380a0fc307770f16983911c0203f76900476be25bf8e040047bfff64f710297f9631c5eb040c594be8a8213561a99648165aaff67f35bcb50731c0b497e1624dd9fa19dba4807bbb0b4bf444a7d5fec902d2499d3b1902e7fc599204064d4617959923f091409a9e020c0dd2a8765de4809c7da09bb1b6fc11191c0941affcd9158eb977e05130f906f958628a4d140d5cdc98e77fba40c76281b1b6f39b94c5beaec10250e0659ee70f6a75e1803e0fb39dc0a1a5b9037195feefaa0a346982066fd988a0fd4cdd5c4a3340c2a921efdd9d45a81b62bf5d0dbaec199b532c0e2a59cb1b8af8e557e00fceca3483eec49af408b9837e73de664177e2818247f7c8bc04469f0c32c0ea9903d46ab65d854c396014c7fa1488dfedfdbf03310cfd66a7afc82df819ec39123a1eb104cc101ac5ca2fee894cb05f813b70f58d8d0d4ed041033efc59f63f8fdf3df81279b979bc2a8709fb0c05e34ba44277d561378603b7fee7537f1397e3c3035e40ef2f01577ea882049e7515032514e195c303d84b16379e8bd3c238a04f07c8b45870ffa7071402232de6160e27a7856281cf9076f78618df46b0c0dc4bce0c4538eee1586077ee1a3cea35bb2e4005a9d45ea26c9fd74f8e05a251eca57e6a5eafc30197d61533b5c3d3963f920608612c8f97524b135140e3965a58d9afa49b5860707574bed064a1a88b1404f99e9dcfde25b2e47648180c0b32852b016fcf7e444e48089ade35fb6ae5def371c02fc3847a80938854558e00a0cf1da088caecc79c70337d3e4d0e53f16f58692005f81403c5396b2ecbc703053c952d272872cabf92040049bfff5c2170ae7d505907fa66cb00acecafb32680a8f3e192078f3afdbcc17ce3330c70300468d62b661505ce1814fa48658dc9d04e2b6c902a1bb6eb5d067d925d8a05554632ef1322d98d040800978006c7ffef7ffea80002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11447584788) (instOfNatNat (nat_lit 11447584788))) (@OfNat.ofNat Nat (nat_lit 11450193960) (instOfNatNat (nat_lit 11450193960))) (@OfNat.ofNat Nat (nat_lit 10784208295582851132838679779460194903154898572430776250687412622860390661538779694710815192758806482778359040974613897471406766199187683965348927565920026953580122238969044916224238812309004567773616391798637598599877119146397132937813893650715765601210624164688524092015900956626495685309348343226124853096981956020970146662838845567248599943707755130149758527267077509838276458041412987529005961161602168210650981636631208104938518679419560314990184512547331109344973174310623177611057664959321623770504616333962577160518606689470112002734762528486990630907995735609016052951978389009735942505946341226025363747782187770254736450429860750163283071895326686775815318595764138925980310264544865549874404717084447761971204667989955946037014872007468643508007307452487043754151473688353163626931928449800734315583536616006012586618855721310638879029137114278204544256054359574918843126466260867561069989795609185006877169165426183696371375107913492742810218631915430630803548801982267645591455326316328070686863384899021519535295225812612272429639647224596592040953061461480697155214392580675752028358214565070465812830867231156316129163530456479947580509708854871937247651616539149935169273055791011569954908806328511716792503463915815178250722783487204398876738964689089003551742798692152195295971814977282306429163797449110688646854988366176905438112900086767594921524440739867928064807452870515838352192534725360458770345622560951208607481628788545240175838902311854037928412515554854919263765711588918142166148087225256819092243980399843831420503203605475972024294259152623801046611922638552525931974418470978444936298402000559557769643379633556267192823949896705617873534497645683037929780734102067322426718881872154920228442778963516636594190263372040676470299630601820599926938795819172155631587445299347835259167633832298275806256802178385536777959156702940197977945161464321582785348869799575388535664897188891905077066491063181707197146574220262187793537788053624528823591560180576172759685255956639074424899396760709178238001425623381602778369602446292194813450953868612574772148676376814913881804206565481777492738646686985253491031666680870015991605434149532714353785913807195965496971871748962487770212769689981527681682774176666733914951889307661420509809195283946206737790362656581272298749307677559883480948435386927374373701045930326321844308130345433690411975246606759105553155346219634575160167794332929247110686204368866411739093368266780176426829621628622807677024159216580488790699934910234371169913159463674444059729017105630322124477943874807718679561700886621441611564175922274978122602905602) (instOfNatNat (nat_lit 10784208295582851132838679779460194903154898572430776250687412622860390661538779694710815192758806482778359040974613897471406766199187683965348927565920026953580122238969044916224238812309004567773616391798637598599877119146397132937813893650715765601210624164688524092015900956626495685309348343226124853096981956020970146662838845567248599943707755130149758527267077509838276458041412987529005961161602168210650981636631208104938518679419560314990184512547331109344973174310623177611057664959321623770504616333962577160518606689470112002734762528486990630907995735609016052951978389009735942505946341226025363747782187770254736450429860750163283071895326686775815318595764138925980310264544865549874404717084447761971204667989955946037014872007468643508007307452487043754151473688353163626931928449800734315583536616006012586618855721310638879029137114278204544256054359574918843126466260867561069989795609185006877169165426183696371375107913492742810218631915430630803548801982267645591455326316328070686863384899021519535295225812612272429639647224596592040953061461480697155214392580675752028358214565070465812830867231156316129163530456479947580509708854871937247651616539149935169273055791011569954908806328511716792503463915815178250722783487204398876738964689089003551742798692152195295971814977282306429163797449110688646854988366176905438112900086767594921524440739867928064807452870515838352192534725360458770345622560951208607481628788545240175838902311854037928412515554854919263765711588918142166148087225256819092243980399843831420503203605475972024294259152623801046611922638552525931974418470978444936298402000559557769643379633556267192823949896705617873534497645683037929780734102067322426718881872154920228442778963516636594190263372040676470299630601820599926938795819172155631587445299347835259167633832298275806256802178385536777959156702940197977945161464321582785348869799575388535664897188891905077066491063181707197146574220262187793537788053624528823591560180576172759685255956639074424899396760709178238001425623381602778369602446292194813450953868612574772148676376814913881804206565481777492738646686985253491031666680870015991605434149532714353785913807195965496971871748962487770212769689981527681682774176666733914951889307661420509809195283946206737790362656581272298749307677559883480948435386927374373701045930326321844308130345433690411975246606759105553155346219634575160167794332929247110686204368866411739093368266780176426829621628622807677024159216580488790699934910234371169913159463674444059729017105630322124477943874807718679561700886621441611564175922274978122602905602)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece330_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece330_q852_oai
