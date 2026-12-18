-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece170_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:43.535071+00:00
-- url     : https://prove2.me/submissions/165ed599-b04b-423d-bbbb-7abcd798bf67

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
private theorem piece170_q852_oai : Chunk 3817101580 3817356808 :=
  certify 0x2faa2444b54a4cee1b2f2c0f7a24c77eedaa361e80b5d45e74b1a8d2b8a4df72d902370bf5c5d1fb569e3dd22f3c9779139a08c703b434af336305b25d80a2e2a628e4e94f2e0310f550242666d8cbe955972e8a7576c166d248f38d4d0016921eaca653483b8202935d91d8d7b28ae46cf0bc5b0113644079f6cf1c71f18fe333fb1fde6ac2ff334085a457c227d45db497f083c9db6222f88c7033be6a58f3da0eddd805bf66ad1eaddcd0946b37b5c056e300e70895f65e297ee9890c82d402ab3f34092a83bbcba5558a3b4b2f24ffac6eaa87f4f011216290f710331c8a2380ca715c59f4d1b16efc033d2eeea296f2019b4b81a602bc22b36e2499ab6ecb9c12d8307274fa8efe6781799d9b758268bb343b80ba6d254acb05ef9606366f312c492d05d4ff74563307845ad96036f5ff6f7d93a01776c70156e6174dc3a0b39182001da4480fd2bd4797886f815b01b6666e3b01cabc71f852c156dfe5ddb9ba3d821540f8cf98c5094698704f4b2551369a046a839cd00f9b014d3ac357603536a3b2efc50918ec5014017fb15b13522ee776f6283084eec02a4f90cf5047e7f9025bdd1bd43a6f34d00d476d7ec106c5599bc658154426be0e55fe13b8c500926ceea2f2805f8df801283bc9c04c5a42b72c41b5dd03a0a89b183c7452f79f949082e075ba99b22fbc216db03b83a7d2ff046bdb780568d10c0cb76b63e8a2b4c04a5a2add3db2dda6c7aa599ddb33afbcaf5785101b6dc6fdb87d861916e1ed921248bf31a5573402c39a362397558149851148a665a447ac703008ff032553581380533d9a26c8ec7c501f939eba804931cc774f5cf941dfaf0409dc946b150463279b4c4efb5ae7e2de83b59003944126c92249c71d8c8d8e3471e25f8160f3a7d2591ea2480796ce41dc30decb3522b1f2ce12fc0b079d3e92c8f512402c3e99285e3555eaf2e125e00169ffffe5ce671e226f5e686d8d9a04c5295cbe1e9b4a8d6153407c69d63f991bc53984ae681009686fcae3faecc7952c0762bfe2d373ef3118a5e68108cbf53b1fd4a22f2b94d01d21e979c3f4af67e3f258119c0fbd71da792f7414900f72150b9feea93bb83920466830489f45ec7af814b01416027f42f10a3c3e56580d019259fb920f67441490226f0f61ba8f1952c19e5811512315a5eb674655349028f817458f48551367392032b5a1195751a1be78f4b013b3f945af1865e57fe9203766de35b7a0734d9dd4b02a98c7bead7ccdc1b1992043ad2c8aaf04476a2034b01ee7f6faa94bf71fb339203097ca02360a20e31752409bdd6de00d5d28c067248043203093a4643b10a51c0988b16a0e7b955fcae6480ff4aa0cbc02c3c79410226c7fff9b1a44210b89207bae5c64b64220c39d14068ca615165035e4329e481ee769a5272f8f177b45004f545d4f25bebba258a0487604710c713caf7747019f9dcc7791155113e180cedf985578b528b9e51c01a5ec4998ab42da238601a0856e178ad700a7d1409964ab4b9aa4ece0a08e02b0a4807f242c4d7d43000e8373df0842ab05f8128f3b45e730220704d1c066af53d7395acba06a280b15fdf15dcc48069d0c080182800e58000380000800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3817101580) (instOfNatNat (nat_lit 3817101580))) (@OfNat.ofNat Nat (nat_lit 3817356808) (instOfNatNat (nat_lit 3817356808))) (@OfNat.ofNat Nat (nat_lit 180782243967864833107796041201172815533737074078874761636864879963380051857637817870920390159629359510106800364077685306205660794053188241586445800367991948531774847815033111451140942582650268490375457487119894113050110122633352238970595913565901186367625276747625273101518764853755955109431229129421668217330669324736988798768178850575212597390662478129705603946854375106769567991995885683849189721851397560831836587017411026911656077716707078128575721851213371724492871174086064048456241932329205230446141369938647346042026789273810489675402487573159304376782298178293991573104625715757328522546154729167862982815819015158794593708253620758553450851193895494508759205884709336930898520573456071983460300115160858174507491765146021573766467399171924105763860356413028714566687232396980990335184020741407680956954722411472526671482959710859060079175912227035939501319981528741030883103643441094319646774982805540451082166263235749995713739427090968591791672344322551718483916547934990214384186011626022705682949969961653473486124169098111865508547849229775392552505935795614267460662030288924512385488245733304200807740417580529677213902430367366069480752160950476453241420664671772859686271198316864823269413221921137157184953771628105778876159603070575188620761666857584035256708923512802963820265349177141379755264590102903408785705369535376875986791680273712958494530417730481873803528116895397951250656581914124594460690564481467987511925623801095435702459841895601282856821744853203383506515508310601512942291447436862890065418668017269560300029479359645622436310465435675882930942274450962935033822639992912577006616798548906126048793422601130480812510442043056884243625295400652081368668190990472974456086478882869263956153565405532311072610674020920333344741921232270979875132952359587146357633591732826941602478375968401462808479076501446057312659478609029512708877442563156930915319466517544482728150002887794045245125538659685243406266773565754653302671501532836273688165928391569701397389342647555408085334626940950358035575872137791933458622305480726485930491728682455740340357662047076365760895517940597595640146720227172294390600246574012270474048121239191734288381312984781573305957888378874868343009737270383236857619467313079573257817101318149012823692392033703143264316116582551518074289162864929265678546857477023880833359736896165184168327828817595559261323103248752869246472211709169973639025410974283214064854010179086417306096765237993204479821672335918925089253413032835128149955383457915390649983552484539769681489894527692919043263238028769589237719462975117309702231628766453845038307859587682042084502553951807794874885543535340336361025043426650027447499525754346413774089441139481552015538875017450510658545216794142922864519416168441470559301986221927557327991737942016) (instOfNatNat (nat_lit 180782243967864833107796041201172815533737074078874761636864879963380051857637817870920390159629359510106800364077685306205660794053188241586445800367991948531774847815033111451140942582650268490375457487119894113050110122633352238970595913565901186367625276747625273101518764853755955109431229129421668217330669324736988798768178850575212597390662478129705603946854375106769567991995885683849189721851397560831836587017411026911656077716707078128575721851213371724492871174086064048456241932329205230446141369938647346042026789273810489675402487573159304376782298178293991573104625715757328522546154729167862982815819015158794593708253620758553450851193895494508759205884709336930898520573456071983460300115160858174507491765146021573766467399171924105763860356413028714566687232396980990335184020741407680956954722411472526671482959710859060079175912227035939501319981528741030883103643441094319646774982805540451082166263235749995713739427090968591791672344322551718483916547934990214384186011626022705682949969961653473486124169098111865508547849229775392552505935795614267460662030288924512385488245733304200807740417580529677213902430367366069480752160950476453241420664671772859686271198316864823269413221921137157184953771628105778876159603070575188620761666857584035256708923512802963820265349177141379755264590102903408785705369535376875986791680273712958494530417730481873803528116895397951250656581914124594460690564481467987511925623801095435702459841895601282856821744853203383506515508310601512942291447436862890065418668017269560300029479359645622436310465435675882930942274450962935033822639992912577006616798548906126048793422601130480812510442043056884243625295400652081368668190990472974456086478882869263956153565405532311072610674020920333344741921232270979875132952359587146357633591732826941602478375968401462808479076501446057312659478609029512708877442563156930915319466517544482728150002887794045245125538659685243406266773565754653302671501532836273688165928391569701397389342647555408085334626940950358035575872137791933458622305480726485930491728682455740340357662047076365760895517940597595640146720227172294390600246574012270474048121239191734288381312984781573305957888378874868343009737270383236857619467313079573257817101318149012823692392033703143264316116582551518074289162864929265678546857477023880833359736896165184168327828817595559261323103248752869246472211709169973639025410974283214064854010179086417306096765237993204479821672335918925089253413032835128149955383457915390649983552484539769681489894527692919043263238028769589237719462975117309702231628766453845038307859587682042084502553951807794874885543535340336361025043426650027447499525754346413774089441139481552015538875017450510658545216794142922864519416168441470559301986221927557327991737942016)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece170_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece170_q852_oai
