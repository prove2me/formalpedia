-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece737_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:50:43.354834+00:00
-- url     : https://prove2.me/submissions/bf989104-cf08-4a78-b397-2ef8d05fe568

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
private theorem piece737_q852_oai : Chunk 46258369188 46294370308 :=
  certify 0x3000270002500061000205ba70d09f496fdf9d31c0d020f48dc800fe89a26480cc5bc754731d266da31c09a5070a21d9b0bc7a22480932b8af9f116eb98171c00f606032a62de34d8a281f776132c9381a92f90c06915478476b3cf986a280106464e39eddcfd0410062d27953a238c739b8a0600a6a3866b6eb26f040390a47cb20ba4615e8055aaac553be09e7c6949027baf3c1afb60c2dd8046f35aa68f20e81efc02500fdcfbbcf46a011a480fc6dbbfd694052cec0506028302000be0003a000b600031ae36fb156115f7472a38188576a9275336d2f1c4903979217dddae0fbc58a381aeaa55c46a9a348e9f1c03ae9c6db321847d53c8e07ee8d124364afd46f31403c031564c7f7e00a6081ecdfe2919a1e5781b0c0cc34faf8c4b953877860673a947f19c4adabb00e7a256920a2da3e282029a704aaebfcf74c3f00f2c398e905e288720449cbe7b8e40d74216b2403a457512594fa939e80321275973ed3323900c916e243c3b2f9a2b63802b2fa7b4b5106edc05d3e996ca782889c802f2202fa132f4d53b8d5b55c0063375cbcdb8665ec0015c000540014c000467e6a2eaac281ca2103240e1efb8674f19b4f47e05bfa443c2ea89df3ecc701770d5743252e83098201c72177526867fac1c300ee2194bf5948c16ce18051c899ac99ffa273d0c0af11c9d6d32d182a208077a088b869388dcec020f8847da7006dcc7e0675576bc5a6f0f753b8cb0100b3979c9a257806d53fa213601b723df1c0e29b509a84ef455c818d12469fe1c49217a11c03f84e203f8b675f3e0806428d1cc0b2d84f6ab53235c0bf91d7ca764d6770004f0000d0004d000093e11bdb8b460c733151c00a92bbd1ff43165782280f4c31d2af82e418c82c90368c509a5e00f99816bb88d33f5eb459e1f1c0e5ff5756cc6b62acd8605752b3649813c6bd4b1400a0e2301c17556e37e02eff292c309c6e51b43002e0e8c28bc394972039d42ddcec9026c79040f59673296dca5e9c81ee781c7d3cd73cae5e72c0311cde37896002c1e800c0e50acc383d0cec002d1edb3d0c16409e080d73f699b3860ecb902a1a3b0ff83599ed1f807ac030cee32d67325854d95c0443b96f876f0465f00f80704e89b30f38c30073245c7c74d9c5a6e9d08eed800f0aee7e9d457b4fe000920000a0008a00000ccbedaa17687239db7920068f3e83d660748a69acb03442778347913562e4c9206c442e24f4102990bf00ec9e26ffd5e63e6637a580a721c8edb504960f111c04229c2ae7a9c724bba2800dc00473ac0e2a39026795927bd8d9c92ee180287ded7c8f197bc1d0c01cec3ee6e6aab5cb362802224d0f70fef87c1c100a5ec6d531220d9805759443c73340beec0800208000a8000e8000280009800078000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 46258369188) (instOfNatNat (nat_lit 46258369188))) (@OfNat.ofNat Nat (nat_lit 46294370308) (instOfNatNat (nat_lit 46294370308))) (@OfNat.ofNat Nat (nat_lit 146734333148265499754597232025325149449365798783302964002734953419225196644102766724590711845106627025214681751127819945305164506052302567502442543422590595871135179345270558654845755930353598629781909888351936761189067527291313728737974324983592250414965453262114191372526083874969412969290012081658973384088160451215230775694774549453414382198883269048198383576301960134397530057936359255842550746363166475010786675448169383471330466160304587779871032241158238417658418863800384233256335128454169776635722527779849151871763612753497944254180879207384450880927039996265718645664955011026519115231012726704987539745782926995396719599834652157388610200645475234468460411253409938811831899116800634613175918974239401216211070940808881517095448421129018126056983661577737100411348985474252109690051752802117961051471910616927883267246176681145761407375779733728358294375157598939865863231620898924680102650998734642252716740674669141514161598467448749793827450780118744158320741499167239467289309344870926678747799922275229887422172242805713672071828024921012124694658799396804054063392985875242517865149259597703848312387825194336742012515731975364262774840547122180369175246748383875561226809048943362134613689771699603808640524659960246053599496630557171839515358357469666607512390985819050335392083505524757993138298146086103804348452511457756434965383532084578474823667196273416497433369379021949046847351049057053600668594870069454862271191226080895273167739812103651498305140832946468452420327201781423622718947200852999255228455454382019712421917509498958823707650775261040543611061670330982850385721676018089964961969181594297641790771008491066250060504398656735265595380751608079704736393920256518298057904472379013320909453550639740334163642428109074401519294218171212412673115610048904652351884425078755586758275663838325182207967893273278531321568595841596620636560831430750391966815014620461661066705490910669967220640903031780837789798634830149966796773183576974340283294354290653218224170443502851414252402890367643530121757556326254778668372692124578984340686658497257014820415931231068473933986581067217357602432846968403006850504421035007403835552005557627943512945515357768623153155196880372656374093058333492574771321019222211440847392608597451946284204482663893457953317457068621424427222876252804933712928366131350535856253084266801720261137252653763144570161363343912048823337997409117588445629391568907) (instOfNatNat (nat_lit 146734333148265499754597232025325149449365798783302964002734953419225196644102766724590711845106627025214681751127819945305164506052302567502442543422590595871135179345270558654845755930353598629781909888351936761189067527291313728737974324983592250414965453262114191372526083874969412969290012081658973384088160451215230775694774549453414382198883269048198383576301960134397530057936359255842550746363166475010786675448169383471330466160304587779871032241158238417658418863800384233256335128454169776635722527779849151871763612753497944254180879207384450880927039996265718645664955011026519115231012726704987539745782926995396719599834652157388610200645475234468460411253409938811831899116800634613175918974239401216211070940808881517095448421129018126056983661577737100411348985474252109690051752802117961051471910616927883267246176681145761407375779733728358294375157598939865863231620898924680102650998734642252716740674669141514161598467448749793827450780118744158320741499167239467289309344870926678747799922275229887422172242805713672071828024921012124694658799396804054063392985875242517865149259597703848312387825194336742012515731975364262774840547122180369175246748383875561226809048943362134613689771699603808640524659960246053599496630557171839515358357469666607512390985819050335392083505524757993138298146086103804348452511457756434965383532084578474823667196273416497433369379021949046847351049057053600668594870069454862271191226080895273167739812103651498305140832946468452420327201781423622718947200852999255228455454382019712421917509498958823707650775261040543611061670330982850385721676018089964961969181594297641790771008491066250060504398656735265595380751608079704736393920256518298057904472379013320909453550639740334163642428109074401519294218171212412673115610048904652351884425078755586758275663838325182207967893273278531321568595841596620636560831430750391966815014620461661066705490910669967220640903031780837789798634830149966796773183576974340283294354290653218224170443502851414252402890367643530121757556326254778668372692124578984340686658497257014820415931231068473933986581067217357602432846968403006850504421035007403835552005557627943512945515357768623153155196880372656374093058333492574771321019222211440847392608597451946284204482663893457953317457068621424427222876252804933712928366131350535856253084266801720261137252653763144570161363343912048823337997409117588445629391568907)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece737_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece737_q852_oai
