-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece502_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:32.345387+00:00
-- url     : https://prove2.me/submissions/931bd761-aefb-4782-9839-596cbdda24bb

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
private theorem piece502_q852_oai : Chunk 22815046600 22829605844 :=
  certify 0x3ba079bbbce03540aa450377591dd0d32f98e738a0754a3bd635cfd4de6b1408d07dc5b9bb8e956528e03d9076c65c4398aefbc700a552ec6ade75cb1402381e77ecd965208989d2cf2c01863902f59156aba568e062c3ab133556cf2ac78cb00451ccec8156d0e15fae581000850002ba42807a51e9bb54f304cd02f8a0af7078211a8f6d92066b53ecc3e7965b7e054b030dfe1a1b2a7c830b0a92073c718bbc4de61f4b1c7031e1c6e31d45049ea52381bf490ddc7bafddcec0e9d2ca3468fc72faf6281a8572d3a589f4dd378c903cbb5af9f6a40ea8402381da4483e6aca5f05a571c0dfa88967975b7bc7ec8e04232d971ee892cbc21924074f5f052de643a44ce596063806e349026c31e100cb022ef44820e93f032b18a06880d67408f9ef4772c702001520007bec8cbcad3eb1d4b0fb2581285e8d4b6c42dec1e8f2c025bf6355d4be54eaa0800592a3b4fdfd121490c08a78cfe46c21840d486068f425b2e70212fd119240e1dfab505bde32c055a4806e45003b20151c3e731c080057800259bdd84b01965279dd88e071ac8edc69dc93a339bcb0347ab19d8b6800f660f9206f790dded71a736b11bcb0309a66bac2805a191259205d2fa482797455997040d42aa56e339ce50ba6281c6f20435ebf91e995c50330f4563a8eed9e85b8a0521fc874066676353cc703d5c4fe64311ebca5f8185fa0233f31a44e83d49032576e99d70231097a07a3cf81f4098c35aecf240c63d05fbd67cfe52c65a680b07b568f373f66c2231c0cfd8f026be4858b9bee960318e0835b7974a2e2f4cb020016e000b4692cc22f64d01ae3923806ea7946c54158f41bac9025955f6db699d3a30da38198fe71cad5d6a7c732c9034668f0a2f443e2f30e3816ec3753ad9f02d39032af95c8be8217d187ce58069a7da1ccb4a3980f972c08005f800348db5a7dc136820dc462817543715b646c32288a32c04acaf353edf36c077e07861be33752b0002f40d24702f7fb933ba586281726400405d3c9da544c9027804ab789b4635b81bfc7d3683d3ab6f7cc92c090a19fdd2586ab93d86040031c001dd91e53cb865f7a7b0f5240c1bab802b18c71fe2999600e7b9211bab70f6657140cbaea466934dee6d9e280413db1b7780aca54eec902001a200107cad691666662334dd992065281b7354d2a7293040f61cb2bdea289f239ae480176c6eccf9eb9f0ec0fa3273ee9b53e6966081afc882306d0b47a2451c0cbb4e64410f4dcb238607357ba2b5c1b5093607240961fa98cdc5a51693fe481000d90009181f0033be62599044034d031d1e6cc2395c2d9286e5818922cf3c8bba0da175b2c080071800547ffed7ffe380003800018000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22815046600) (instOfNatNat (nat_lit 22815046600))) (@OfNat.ofNat Nat (nat_lit 22829605844) (instOfNatNat (nat_lit 22829605844))) (@OfNat.ofNat Nat (nat_lit 1814879906570600267491422962818196569182572575965459767810737014455955032661437044888287317124754568280783890420598413641823916978122220607083281230892161635329503619872821658989067211879883205315932263952312303392291172906608022228793054658077581085646240378608865735032146502309284466324316206402568414237254622426107201407268811270306853503552264229611718649926447599068898397649102203264611476954511376833438010579867267433486977308575080600312025328806616396626526381733285552352103090103398824417600283130695500041602735646526256782956175572352388328169105516445593115101635478619518106019281320470647393460767510836276548821851858242621989166665380800674478411084337538605194994808883785937533993581864193401551032796601077722456456152576619547625138008986364831463092297562860024415871035926621065379135558875844247242375112929386819945294742406068426252585171819574242418380192768582686022723235316283466306761818212422483822719540050766760304237571019975393696719641818627836741539976677980916640452472486303573859374541334461669440696426571527123296877671988348145431061384520463275133603866370480862423178908267206856193017861596005390484136192668730120733551258135275136101900571874947304728694140963678700156007814897066710335834801438420766590330119713915516970553899577421165743378259050244989824045044000421661539899093612579258315910471762047451677603138908350446726111832407097191668999525058788925602278212642682610967170306874360295495498319149297052993165331201575358901601359172794729815694271374763276685058584873741221337943042681004511577505191536727395530927312847413138283804999061167279982918827605951119886680051762800420445450600654366304904884192452554126601663343577974726563177326240550177751260322130809701084157910931799219517472921562028574439417440609877647952476859066619150385748567850576553776855156542750917337116785949299250572210884274985683812359745032335598513269710787929955055132020691670155609529554393877040727230233578329743292565328890960881374828488229201280682537998718681875968567178979469565319244368972940096031715979287204313565470132641033728821238260183352929256029524872340285520410188722115147119799892615451093853969369052313805954338152023634490723882181371890196636941555815186858309167737202785716471981903515459616184205179728075724359603668390433736969154258647913588309798009304607773535646515205) (instOfNatNat (nat_lit 1814879906570600267491422962818196569182572575965459767810737014455955032661437044888287317124754568280783890420598413641823916978122220607083281230892161635329503619872821658989067211879883205315932263952312303392291172906608022228793054658077581085646240378608865735032146502309284466324316206402568414237254622426107201407268811270306853503552264229611718649926447599068898397649102203264611476954511376833438010579867267433486977308575080600312025328806616396626526381733285552352103090103398824417600283130695500041602735646526256782956175572352388328169105516445593115101635478619518106019281320470647393460767510836276548821851858242621989166665380800674478411084337538605194994808883785937533993581864193401551032796601077722456456152576619547625138008986364831463092297562860024415871035926621065379135558875844247242375112929386819945294742406068426252585171819574242418380192768582686022723235316283466306761818212422483822719540050766760304237571019975393696719641818627836741539976677980916640452472486303573859374541334461669440696426571527123296877671988348145431061384520463275133603866370480862423178908267206856193017861596005390484136192668730120733551258135275136101900571874947304728694140963678700156007814897066710335834801438420766590330119713915516970553899577421165743378259050244989824045044000421661539899093612579258315910471762047451677603138908350446726111832407097191668999525058788925602278212642682610967170306874360295495498319149297052993165331201575358901601359172794729815694271374763276685058584873741221337943042681004511577505191536727395530927312847413138283804999061167279982918827605951119886680051762800420445450600654366304904884192452554126601663343577974726563177326240550177751260322130809701084157910931799219517472921562028574439417440609877647952476859066619150385748567850576553776855156542750917337116785949299250572210884274985683812359745032335598513269710787929955055132020691670155609529554393877040727230233578329743292565328890960881374828488229201280682537998718681875968567178979469565319244368972940096031715979287204313565470132641033728821238260183352929256029524872340285520410188722115147119799892615451093853969369052313805954338152023634490723882181371890196636941555815186858309167737202785716471981903515459616184205179728075724359603668390433736969154258647913588309798009304607773535646515205)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece502_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece502_q852_oai
