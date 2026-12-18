-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece443_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:35.02268+00:00
-- url     : https://prove2.me/submissions/dd4ef9ca-0edb-43ca-ad72-8f05d13bb714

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
private theorem piece443_q852_oai : Chunk 18818252296 18825753096 :=
  certify 0x1800027ffff8004d7ffffddca23194ffa595b76e4807d9e86f8460a753a5c501b34a704c8d7bf847a00d6528b484eb05863f00d61a0bff8138893ce9658103767aaf939a8e28fc0219eef05695afb9dc7a4818c6073a070a8ca00135ffffd92484acda57a0175bb59a02ddb99d8d78dddbcd1d4b02366a658ff604675f7e92047addd7c7e16abfbf514014eb66191cc443ce7e0785ffb1e52b04b861040fd79642bdb14a487e6280b56c7a9169ca5467f4503fc039bc74124beb782070e1493532cda74e403fb12d9a86e857eba080a16bdd3e4e2bb110a5f2c027247f52797ce657601f77b8b53c90d5027b2cb00cf6a751e6c6c51b0fa920173b97c94809783f5040af93edbc8e9a066e010d7d4651bcb971316de7dd7036579058466978f71f174ba298352853854e6d3402b434e9127ab6e9d036c7ea81cf7fb9eae4446cbd50602830141802c614d6b1896238cfc0150d1e37ce5d5bb5e4b7ae2b601aa56ab1569af4d3ece5d0fc9703eafca7e00f96d5a2af950ebeb6cdd2564051e1f6b5826585a76b9b1f6393f34ce268d893c0c84263dce0c6ae0d962800770cd4e5cf85838fc0365bd90cf84477e2acdb8c1b606f0febd47e26ecadc92bd3c5489a67d5ece2b81bc3faf51f89bb3e9963439c6a786a2329606f0febd47e26ae00135ffffcc79d2cb80499755782053cdc8984f4c679a389240e9d8c17ea8793ad74ce4805535b45a53b690378f1c08b681f280d3346156f8e05ae111419d619642cd140e5a4f7587d52468d586066a1e762cb00b9dbb00e88cc03dbd0413cdf8191209dcdfd2b00639c501e0f3b880f29323ff729203782b18ba391ca4cf403b8b3c383f4474f7601a98ec25053e2ec2431402dfba2968ab44490c6a2e880d5a75714cd147adbc10be5ab0348b31e24a8e01337370158eca76e1d2a25301cf7b3ca8ef5578da3b83f42b2c94be5ec903e79c7daa3a91461182016c43e346a549ccc3a4130bdb03f2e48d3e390ed97a4de192465ca9551fe10b3c06133238da1555b16b750b8fe1e9b3eb0402a91d9bd26b9e2bd483ea1ac809b2623e87f4492b8ecd153e690e6ae4e16019200b00fc42bb9d0c348004e7ffff03310c32d4a4f066ca8e06a4b87c27139e46300b24026fa48c0767a653a88602fc19eefb39ed73894303d6b6d875a60809b808f176c447044a16ec038038b8c3b84da18edea6814fc44fb78a0474dc0f46d8a29c82954b87e04331468bba2b275035140099322a4ea33c94ef9b960733923a323b02c368004e8000b8000780000800017ffff8000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 18818252296) (instOfNatNat (nat_lit 18818252296))) (@OfNat.ofNat Nat (nat_lit 18825753096) (instOfNatNat (nat_lit 18825753096))) (@OfNat.ofNat Nat (nat_lit 4316579130585029014098188731116361844258826951030485352238308960450003117310305215216812521165041140849412664552063149221677426249980597176059458715239994929116286304202074613227467558061476311858359504102252496429919912767716157368632058225867188897305865903895285773342829328616381687000545662933387236409663460858793860459813430860875331833298934986588909873240666708722120329521059158176849542344260150642056738635228776746885809556618730251718614823528948728448136953040339259859127592421722409477319359876360266143057136738174143280822415617010114182511087032049562046598923629453414117605227476158003920807339026923961627497936983745602758000427580226140116800267108907508349664495106989879843023200027275902563892318630687920176621988775905149090217945653490105114034985572639299807375103971563509813079194096700188700427094219610103000702058653026577163453294342025611731126229649334336168889374837151929220506899238872254644880371323759814407624937371955913734946808861581616843634339149805083094249051784628566630050285634400517104028952298062052957522870812605333896222652182942473575005537090069417901318375029415102150321309875442841885171026018494747857372976468767564625186752823304372976097544033663418316326028079268385732151075650788733470797525812816699449259628079618999463568879696386429659691482997960108550141479962751397904737429779412100121161069522853787224567679375824184094911052260529690585123059122171635286025057536086456776186352006822425543566059344430013581969104389831319370650393560126277061336818637626117941434768187007841337640450898706314781543944883615128000362747450754250418901597369397992928708548997802881785766479389934250149009991711527106387734016725085090712566420212682461369065332599225491278084760135885496762307800110249048848721789087522421125508865182459108128419014947284108213158596738948648503616123421029607868513701244296848660428017248614774258429395878972069152491886167853585710195702095093218078442508610992498273220385243716811875574917518964829303772878795749654721650650039352980607016371567835660677790015489489843088302900821334749820822897326355272787847882781769019011186779504234597071978112248674562062044451595505556560710088401490372937994518576740285466341277700) (instOfNatNat (nat_lit 4316579130585029014098188731116361844258826951030485352238308960450003117310305215216812521165041140849412664552063149221677426249980597176059458715239994929116286304202074613227467558061476311858359504102252496429919912767716157368632058225867188897305865903895285773342829328616381687000545662933387236409663460858793860459813430860875331833298934986588909873240666708722120329521059158176849542344260150642056738635228776746885809556618730251718614823528948728448136953040339259859127592421722409477319359876360266143057136738174143280822415617010114182511087032049562046598923629453414117605227476158003920807339026923961627497936983745602758000427580226140116800267108907508349664495106989879843023200027275902563892318630687920176621988775905149090217945653490105114034985572639299807375103971563509813079194096700188700427094219610103000702058653026577163453294342025611731126229649334336168889374837151929220506899238872254644880371323759814407624937371955913734946808861581616843634339149805083094249051784628566630050285634400517104028952298062052957522870812605333896222652182942473575005537090069417901318375029415102150321309875442841885171026018494747857372976468767564625186752823304372976097544033663418316326028079268385732151075650788733470797525812816699449259628079618999463568879696386429659691482997960108550141479962751397904737429779412100121161069522853787224567679375824184094911052260529690585123059122171635286025057536086456776186352006822425543566059344430013581969104389831319370650393560126277061336818637626117941434768187007841337640450898706314781543944883615128000362747450754250418901597369397992928708548997802881785766479389934250149009991711527106387734016725085090712566420212682461369065332599225491278084760135885496762307800110249048848721789087522421125508865182459108128419014947284108213158596738948648503616123421029607868513701244296848660428017248614774258429395878972069152491886167853585710195702095093218078442508610992498273220385243716811875574917518964829303772878795749654721650650039352980607016371567835660677790015489489843088302900821334749820822897326355272787847882781769019011186779504234597071978112248674562062044451595505556560710088401490372937994518576740285466341277700)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece443_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece443_q852_oai
