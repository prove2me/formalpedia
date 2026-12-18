-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece635_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:07.624146+00:00
-- url     : https://prove2.me/submissions/579b1b35-62d8-433c-a4a2-e88fe7742867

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
private theorem piece635_q852_oai : Chunk 34366094641 34393059756 :=
  certify 0x1da1ee84b6668d931e81b562ac753810ec0098d2c0e769993b387f69a800d0c8f961d74cca32212c0230409ccdc1608266e8e0400053fffa9ff14bfd9d9a71b4202cb00142d1cd6c0e63911f80314823d64401efb4d4503fefbcd2ba2ed0b85f81d05f421028a55936fc00c6d4739a4f85ea920819377cbff0c90c889410200091fffce018f6409f7b6501068a07de38336621abb5f1dc703e327db84cf4d1cb768a073a57d8e482baa5f97140c3135d9787ddc32b208190de761472ff1fa370c0993c3116f0edf5dee8606ed71f3a442bfdd9bf03e160b3060b429981e98342c8369b13eec02c55005c07dcfe6e01686a3bba170eaebf7140ee5d05cd4596eea528600ca4ddcc86e0a996ec303fea853bc370b9c05f80604910bf0d7d7498b0c0800247fff2d841df860f3f3cc2ecc960156121fdea52815c94303adaf92baa72e5c7b48a02f82134a2a1bd8b73040d1cd4f4df52c5e887e075080f8e9b48018e403c285490f2fdb57f878e0400123fff8edb02481b6e29cb8371405ab8f675180793f1068e008b1788459057ad7d040c52991268774b758a081a8733b6ae775de98fc00977a6ac14eca7d65860609a8deca67549ecd4300f5ebe472cf32ad2a0a380d83454eaae3b234bbc50055bfb8ca59526ae1820161975e39a10c2fd2f470200095fffbcaf9d70b3015d6a656181a6ccde795b9e3ab0c1011bdc3b639c3d5ca88201fd2f301713256405040f5128d695555536e06170b84d9b652b2a1bc703d5dec59c9a18f81df805d6d150e065dd84e4c503a8f3ec9b677efc45e3920400133fff760b4cb21db5383a3da0d340d9c40ba088bb5949e2b9602eb1b55e3e42b80ac9140a17a321e0efc67da9d24801075a40990789f2e8b4901b0b90142568873d1d8a02d3522e6f11b9f753f0356f56ac6d06c12d678a071d35a0609ad5b5ecb4703c14cef592c5c0d62b8a03ba06764a655df52304006aef3df3c3515867e06fc1342b37a2da3293c7022ec170d6c7a29eff68a0113f79aee986f3365040277af020e5ef5b3efec9603fb316beb2a2861a943033a1d201f5a8033b28a3819c74bd8cf6915ce68d1c0800277ffedd9cf240f2a495c3d5a3a681e08332e334fb25ea614903f6747e9c357320f4d8a065209c0910dfa4d88c30371db300ba28da8b2826580407c5614101cb41b06b2c08b94326eab42a851186024d1f50e8f79b8c8371240e23879268df1eb69e812929736b4e31c1a536c90136d7fa3738f3f8e248258100050fffd7191f162606b23842ce72c0c2854a19fd590832c9a96055398ca1bc9fef7285140dc5b69f1b16115d9118e02a46d4e39eb520194f470325b5efe1f0583b27db6581c8ec0197ba596ba4fc07de7f4e7b00c66673a2813cb1b566c2a7c93750c0321e80217816c3d3fda48005ab05c0b962025ec5d2c0f8b05f5d0d63af1760400153fffd11031aff61b6183ac47240db080477390a637d3b596078eb54b4e64dd0a86612408002b80002d41da2fd38278bc0328e0686a0271899394e62f1408002d800227fffa7ffee80005800038000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34366094641) (instOfNatNat (nat_lit 34366094641))) (@OfNat.ofNat Nat (nat_lit 34393059756) (instOfNatNat (nat_lit 34393059756))) (@OfNat.ofNat Nat (nat_lit 2990957327707219794346445928673210161614985511453618899343797100728362671326311941155610746363724326637504520772409572514964041148903382127313013936277403404727143560699130774436758736737056167672624944527585726691673727208337827208056100618160123328398697852580071949962269116641498765691250378047294038733450611907140861750142668426307743513894212836014074993303947099765581027264665143259180494508413080521957859890226413383853371967191671570523090965884701732827385341807222777243049998014483787414221763004559772411753964787374875559847783713144137085670257444882807474011451401220946024690705470900375090480060276140598924449722216872744388495940569203121249429154374644169522202844160089434273476646653490451796218718177671381241577631022384508398009068197801211936465630892271362486848256285764379698640830739625448520936708390367430202448811698474639989051564872692175596312922301891096545331368384998006863075756563419239836687835134588668472262793868499342135141900696064820782577993914311135898671677662504684434920941587068661783310763710095639576554467532935998635503468134257153768713188323184843498021439007078221425098449838552605455188258071335802016661193844179956647868337569023902440580731177947656509740822929459810365553687105988373826976781954369371924758420620506462395834683470145592839065210622577442271960731743409975867470589568405668324874890445098528938009546729455235929551458212349086296319933324308555983644235985110380125493387545245823361285447720757490179162784617411809476053740305442366822214296315778890866834604361839014875543376992787021833919731092058122738507722101308624102335479725481768798698112814861506891528624419619805127995373616330951697434774952150943611537253676529376136985102655745924160964376159896387601047397651478897161358979192929325032253719637416351543606909327518170894591034435140577385963339041896681242001267663988188961992629251588375714597281811017298410260262007883226209336103928023701578423564789186241173606746910527316414675595722571923979655869412547379237550256867329374380124940081862410622011719669377385143071447846959889305187064521686208788821858311810800294345588246419280761473800168721309400091772816040934705628622639614037953811996914315471513498125978312996205695205579039451707062160122284106737475620017097693709690082958901204181281046043335526421340055348999957122081189094364470391351572696472737270148013434763156676920342101068519449911458093786435283840325563432986212855365482803929750308191020671274785047045635726102885232915454125134133793202964503872291518013479724712766375516374458985993010646007449602467064095820057069901756467510766263025663881413836398408780394414605440613894765150216) (instOfNatNat (nat_lit 2990957327707219794346445928673210161614985511453618899343797100728362671326311941155610746363724326637504520772409572514964041148903382127313013936277403404727143560699130774436758736737056167672624944527585726691673727208337827208056100618160123328398697852580071949962269116641498765691250378047294038733450611907140861750142668426307743513894212836014074993303947099765581027264665143259180494508413080521957859890226413383853371967191671570523090965884701732827385341807222777243049998014483787414221763004559772411753964787374875559847783713144137085670257444882807474011451401220946024690705470900375090480060276140598924449722216872744388495940569203121249429154374644169522202844160089434273476646653490451796218718177671381241577631022384508398009068197801211936465630892271362486848256285764379698640830739625448520936708390367430202448811698474639989051564872692175596312922301891096545331368384998006863075756563419239836687835134588668472262793868499342135141900696064820782577993914311135898671677662504684434920941587068661783310763710095639576554467532935998635503468134257153768713188323184843498021439007078221425098449838552605455188258071335802016661193844179956647868337569023902440580731177947656509740822929459810365553687105988373826976781954369371924758420620506462395834683470145592839065210622577442271960731743409975867470589568405668324874890445098528938009546729455235929551458212349086296319933324308555983644235985110380125493387545245823361285447720757490179162784617411809476053740305442366822214296315778890866834604361839014875543376992787021833919731092058122738507722101308624102335479725481768798698112814861506891528624419619805127995373616330951697434774952150943611537253676529376136985102655745924160964376159896387601047397651478897161358979192929325032253719637416351543606909327518170894591034435140577385963339041896681242001267663988188961992629251588375714597281811017298410260262007883226209336103928023701578423564789186241173606746910527316414675595722571923979655869412547379237550256867329374380124940081862410622011719669377385143071447846959889305187064521686208788821858311810800294345588246419280761473800168721309400091772816040934705628622639614037953811996914315471513498125978312996205695205579039451707062160122284106737475620017097693709690082958901204181281046043335526421340055348999957122081189094364470391351572696472737270148013434763156676920342101068519449911458093786435283840325563432986212855365482803929750308191020671274785047045635726102885232915454125134133793202964503872291518013479724712766375516374458985993010646007449602467064095820057069901756467510766263025663881413836398408780394414605440613894765150216)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece635_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece635_q852_oai
