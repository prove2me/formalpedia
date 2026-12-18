-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece290_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:19.582338+00:00
-- url     : https://prove2.me/submissions/e545a1f3-f730-4396-86bb-cad24ba80496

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
private theorem piece290_q852_oai : Chunk 7715248840 7715262712 :=
  certify 0x1c70b5625d13bd4fb7f8e079ea7d9b17667d5de1140554395831bf509ac54505aa816cafa6b4b5c7462ebf5535e1150774fab8498c5ea81e5a60e9003998eb8fc9ec1f5509826d9b815a3e85f1331629854c503adc3387a3659296982024b364ec225e94cba85bcc5701adf49a3d89106371ed941a33ab75220c0b4301dce41b59c4ed96296180a6fcdd4480faa2c6e4b886590221abde981a47d571ee49fdbf3daf7168352673404a52f8afac596c63a6f27ea800999a460f8c878dbc472e0f5b019328675e36680ac4a3515de39ddcd1abb295902939d292b053c8db7abe404bbcf0d178f1d11c058673ed40dca523afb87a880959d17fe06398b4f69666f464cc769c2c9909a01de2f3b6a0bfee4720cca5540f81300213008f5a78d069256424d44d8914f2c038e697260cb2cf7a60808ea669bdd7a351b33c2d3c07089ec0a048a116dd1fa311d6516c2f52a3ccb00b3eee492b8191815f80f227a64a4e443742a9c9021df93b614584083b820212cfa2b9b5e1bdac2cba7540204aab49918eeda734e0c9d395c6c79046972c090d16e7e4302aaa1608031e4f53678e5f8b5845014c3a96e75ba1f1c1a466e981833156cc7b6a8b4e2453fc236155a85e3f79202080fb88058e1b894e96cb540b3911b87faea5dee16c4b32381101dcba4700e3985423d8feaa7297b09aa04543b4f05335cb2e7afcb730065e9782d98a02e11e5f09a4a214af40eb7fd79582b8767556281e92d6c459e5614eec068aae5d375d3fb2c4860345572e9bae9fd962430152afb37de24c1972026714956ee6c72cd807f544098d955e18438a65aac18579f6994c35ecf14044f1a599202e60e6b459b16c805f2ff9f96856c4eebed5784cbc5a4477280da26815deba201c2f5f7dc10c0476e7e5a09c23e98781e9e03bda452a72d9ac34f5a20d0dd3e893b518603967b446f791b4acd040465701ad9fc3550bf9cb9e04af2f575f853aecf0e6fad9ef8c2bbcbac6581ecd286ac431d920bd00d8db217f0f8358feea6580a529ab6942cabb32fe227c0a24640432080ac404fa27b7c5ec7ccd941f6c0d4d6d56f0141f1a7c4e53cbf68c2f2c903f1c0f1cc6f3f6d891f387e01fe27731518d4ec68b49db5403a58f653ed3f6b6dd25fa0fbdc3ac885b7805340be5f7fd0e9dd6636ab32971b371037e33633c03c66d555f253e450858e070cde9f6ff71a923b00d3370bc073d5be9d929e781c4a10598b207ab4e0eace0ac3af117f5ef699a01002dffe41a6d078833c915e8bfc5eee380f000337ed4ed892bd012c7971b424d59a6f548dcaa00f3e5efbddd18c39c8447368f9b36980e081fdcd76766c9388dc03b906bfe3dbb76a70e8e00c6e5a3fbd6a2fee10191be47c9a3ee0809ffa4b1b99326340d18e638dd035fdc3b6673f73c71fa38bee5ad7b520822335340e9755929924d862d9fc3d060b95d93553b440cb17c96b9150cc8e20808f2f647d82c12bcbd0ccd0313dc53687191b471da72eaa212cd905f6dc47030bbe2ce9a1515b5c44db7cb43a71f34a4b0296c5e38becf2e93628a023d785aaf8d5ca4446404d3036073c60b982715b72a31bdac29f1f88e0fcbb3c07015998f080f5d96ce6eda337314458ee44b022090305fbcc2f6a7a180ab015fe628d208f16b5aac6dd032712aec324f983779fab1c78b7b4c8007b0e7fc3540e7f2b3eaeaf3a5a708b53c0f07658d2a5611c05055e78ecfc16609ed65fafca70b525d0c0ca09f063b54d4744c5365c8fb66593c3240fe3ee230a27f8c677e016108717b5fe5cefc6df34023752bd69b5db65b2a971e9303b982e3b001dab85800dd55db8f18a13c143ada7084b3c0f76de4611f88547438606ffb90ee89a17ec3b01269796a42684da2cbace781967df326e0aabb13616bab7af6ce91ae119601010bd129a2bf9f8ce8cc40fb713238a012d051ff842ec8783f011d4b85f74c3bab7d8206fe6b5e8e93c2b2d91d4b85f74c3bab7d82064780e7c483ab2f35fead48d8e83a7b7e05408d1e99e8ff523db45fb86e7dc5b99a0167080f6ca821a1690409cefa3da0226b16e0230343832ea7cedc2ddb340357564685e275d9199b1a17790f1e6e406dd6b4ae6954587d7de743c78bce101e8322d900ccd8d0bbc878f371f25e682427211aee6c16876e60d331e481bd29eea78fc243bcd0c0c07791dbadb0006e02375f756425a30c849e965540d8c1ec343e51bb6dc2485381d4e73fb3a3b1240da3587b862d45c8f0e10e0d0a8bafd70c0da8d136f654d4230af9e00de52b7e274450d70140636988d6a4d97230c18ae69d80038800047ffff7fffd80002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7715248840) (instOfNatNat (nat_lit 7715248840))) (@OfNat.ofNat Nat (nat_lit 7715262712) (instOfNatNat (nat_lit 7715262712))) (@OfNat.ofNat Nat (nat_lit 381694489018546846269216757238187074705638768779970995897927667827463477494805941551376962070551279892996548324924640355658193167121117414167255608362081536363308305862216520699297673786355196902058893361597786581655664860330110373789138527892063977306757683506014173997430209710637407744309481490722096869963127516856916979955176911543934129733708677416841704352150413624478433401862350820390341610559087153167042973183501861270101936068704195702077856318603031054540768358162633920367057729384648858646006766525959571846045467505501016321743677947887289621139613514543508320578051723231113964081340803490633065242657293313900013268823470252107223182436391711533838214961525327676647164293232299135442734024343227727872612213193280548230848569141427285936016758688125980766981767805718364299028462363567442894952706946583975976843140016354935741876655679416226323310852681508998697196983943057754215967030384827606289063304233263631841968705212595954246404369546058376952677710232014162678841976757386641585349578657044525707341712606733857513410309849469694542762180090329025889256521384607277100934223140332566546749759183593513726536024691662477184518253504615570963102440266603577013409762331103728533801186102049547691708271502556279253747978015035316515630808606989614055515707778189340783566457814239832280912849825097083747769949883058340629402161592336911883320458838866566139382057490945841862240651296200523612814338620136468539076015165091795227601199743567188144292959471927476708413574635208539134096389838469863322167627788662489816773513701899619321016317708579625927750927108036580503653899310143077446864384511711851765863790685147248619119723989457161120254413280166144499917309159125165082515042325284188610342045056508069940114178733380668560506346379884037230965757009860807511794577489959309061829462292892423590762898102697378731775009784977870747479055000956479786016704001700756853000980215848569158488132490643327192670347116755382451497235727842615171824241103553158565938743349157033882457817576411194964398247040956659035381436541874464729672941920572059611530646598354309501325179040213673242052310421484324611432026473254873350734089772626738355665273096735956511137645445204929505118896953331732578769721696301406124096533466562353055292656528572726920780721976226403380971162983392757688876430760296289901220672168323666576592721043181679533865459259172270416027219955166674740536466224328026812111953663972561191074921893777226778083081094302346681540318720655188985284186684364790923506899926054523831526044256700572742720620413736841552403554755162060346857086478398248681105090680120655825647623481803419088841748952049919022910632055197636472518718280469405472826677813442843570343501681297286466828213800043050924846820394613407044637237898931603341716230657177571349477242842903625021733217772449875301633243243528669320099637754022888139467065814521887311683250361162460419641901932687935532088066680891564257910154497050466070255643414240608137344002678043447580327430792603878208071870518333945505471561756311652183677969400541435465784281482335082035808670504767488957005273722241776346130889855419567870130630241442138893887072876165515543418083661515960944550259151592331083864234213076927652257041015997892265480431598906387799836329239971244110820754003039917899825630111509859330235570096024340132036304275883804770654403440144223759639273556738909479850163540671673949736968435605590075163170908070569813373982737373748763620154141281974919732840914917136825179958164325117084267455969093348653446842923503934489527206124398155976369840732031839236200960321353159769836442710799172732421837633456304391519535769552389638460375343606541283357912668883807104381679201116072825780774702730555329642256326459803237167019537679752797325614048190149249329568253856940556190727240638860087839962053172871648420274615599789414915930297336575712537616020371806841201783222309226678785649603836760913683315263662074421737939660670916010574799212875000002187270235742535681) (instOfNatNat (nat_lit 381694489018546846269216757238187074705638768779970995897927667827463477494805941551376962070551279892996548324924640355658193167121117414167255608362081536363308305862216520699297673786355196902058893361597786581655664860330110373789138527892063977306757683506014173997430209710637407744309481490722096869963127516856916979955176911543934129733708677416841704352150413624478433401862350820390341610559087153167042973183501861270101936068704195702077856318603031054540768358162633920367057729384648858646006766525959571846045467505501016321743677947887289621139613514543508320578051723231113964081340803490633065242657293313900013268823470252107223182436391711533838214961525327676647164293232299135442734024343227727872612213193280548230848569141427285936016758688125980766981767805718364299028462363567442894952706946583975976843140016354935741876655679416226323310852681508998697196983943057754215967030384827606289063304233263631841968705212595954246404369546058376952677710232014162678841976757386641585349578657044525707341712606733857513410309849469694542762180090329025889256521384607277100934223140332566546749759183593513726536024691662477184518253504615570963102440266603577013409762331103728533801186102049547691708271502556279253747978015035316515630808606989614055515707778189340783566457814239832280912849825097083747769949883058340629402161592336911883320458838866566139382057490945841862240651296200523612814338620136468539076015165091795227601199743567188144292959471927476708413574635208539134096389838469863322167627788662489816773513701899619321016317708579625927750927108036580503653899310143077446864384511711851765863790685147248619119723989457161120254413280166144499917309159125165082515042325284188610342045056508069940114178733380668560506346379884037230965757009860807511794577489959309061829462292892423590762898102697378731775009784977870747479055000956479786016704001700756853000980215848569158488132490643327192670347116755382451497235727842615171824241103553158565938743349157033882457817576411194964398247040956659035381436541874464729672941920572059611530646598354309501325179040213673242052310421484324611432026473254873350734089772626738355665273096735956511137645445204929505118896953331732578769721696301406124096533466562353055292656528572726920780721976226403380971162983392757688876430760296289901220672168323666576592721043181679533865459259172270416027219955166674740536466224328026812111953663972561191074921893777226778083081094302346681540318720655188985284186684364790923506899926054523831526044256700572742720620413736841552403554755162060346857086478398248681105090680120655825647623481803419088841748952049919022910632055197636472518718280469405472826677813442843570343501681297286466828213800043050924846820394613407044637237898931603341716230657177571349477242842903625021733217772449875301633243243528669320099637754022888139467065814521887311683250361162460419641901932687935532088066680891564257910154497050466070255643414240608137344002678043447580327430792603878208071870518333945505471561756311652183677969400541435465784281482335082035808670504767488957005273722241776346130889855419567870130630241442138893887072876165515543418083661515960944550259151592331083864234213076927652257041015997892265480431598906387799836329239971244110820754003039917899825630111509859330235570096024340132036304275883804770654403440144223759639273556738909479850163540671673949736968435605590075163170908070569813373982737373748763620154141281974919732840914917136825179958164325117084267455969093348653446842923503934489527206124398155976369840732031839236200960321353159769836442710799172732421837633456304391519535769552389638460375343606541283357912668883807104381679201116072825780774702730555329642256326459803237167019537679752797325614048190149249329568253856940556190727240638860087839962053172871648420274615599789414915930297336575712537616020371806841201783222309226678785649603836760913683315263662074421737939660670916010574799212875000002187270235742535681)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece290_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece290_q852_oai
