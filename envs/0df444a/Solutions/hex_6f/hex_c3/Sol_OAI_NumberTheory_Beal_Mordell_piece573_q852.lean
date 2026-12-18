-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece573_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:08.812562+00:00
-- url     : https://prove2.me/submissions/089dcd0d-21d6-4a91-b6db-3600edf105ef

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
private theorem piece573_q852_oai : Chunk 27063478744 27076141537 :=
  certify 0x28a4efb9a481aa1f797c902b4261e99bc0ec6e2e18048320c93c465b23730c03676b35a5fb60b26f8602b4f03fafdfcfb8070405c479e83c80fcaf96080f67878ddb7324859eb1c0152652977cd3ec8760176fc6ceb1e04d99bf00e8e8b1531c4ab1720703325f64986367e7040ccb3595703b904d0d86008e5ee145e6a4ed408c26fa6eee0a1b43c7b960172ba411d7b9b4a58f93fc3640702e787af48d29a793d203b42d8025a39d3c9009973627ddfdbbcde723b76b803db00a3ab46ab9d17706c944d7aa384860587a82a7b0d95bce40168f04a8beddaed244bfea6039da1f35f56d2c375060283014180a0c0505b4001bc0006610ba038d994b23ca1acb032fb63f4cf6b4baafda381bed1cdf729bee49a8c50086abd8a3299193128201e5281f8b478d1d50d140097d446d40ffdc77602c269b47517eaab701b61e1484ab42a5c5663800d04368f4aaced20fc029ccc078599df2319b523a606f0f05e807ee632e4f5803e05f9a3f6d059e5802c31b50c419caa0afc016330c7f66bcfd0864a8a8806a1ac48d59f2cd60010600024cfb5853291741f4e38a0303006f66a2716d9db59eae3818841316941d903c104f2c02713edb5925d01c798604001fc0003869b5bd7c6165315034cb007fe66f1b4776ad469e3803587c3cc48e9d0e964500e7f3a4b8d959fb618206b00e3586f3627ee40fdb140c39afb3b30d5e480699d2575493335d64101c856c24a9dc272e4a82580497f65a6787373f8c100ac45fa76f6097e766932780ba92f70a852ebb48003d800053766a37206773607216a681a7f6eaaf9791b8426c500c67409a83283126aaf920512e76586f1421055fc700fdf95431a40b93111892006ad103be918c6cf91c7027a05b42bec83974f82013f4142ab056e5346b1401105dbdff5a48d497e035dbec1170a3bc2bb025642602b1bc223c3820686970ad4f9e202e404b5c3e86d9611ad760154915630a34bcc7d412bd3024689f790df6b2171f71ec64aa2d13c31069ff34010ccb363379d0d84f7cb03ae028d08c7852df7ad3eb9b1ac89bfd75f9c9e99601928b003a97a197d69c70140cee853f5380a0677429fa9c019cec3c3c85b0ad25124806f92e1c16510c3da410050590174f6d7e314edd08aa04eee2c78768ed2d3b2667f1a51323deba746a681bbd4b8b1ff8acca000ee0000cce004be1b382c29df81383ec4fafe840464dc500f5e2594435671411f810007300003a5f3209f3c04030aff4cd037b4e269a362a9b3f8ce580542f2ab99c77cf30a832c0881ec6d0057c77be62e480c57429ba602338623c502a45cc95f46df0cdd8036915b264f2b59b69c5018e03010dc008802cd8a01baef9f74099b60ef408003780017800098000180006800048000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 27063478744) (instOfNatNat (nat_lit 27063478744))) (@OfNat.ofNat Nat (nat_lit 27076141537) (instOfNatNat (nat_lit 27076141537))) (@OfNat.ofNat Nat (nat_lit 113001643580870988353213506889612511795913814045290159482069427520476889071207725949186385549479176930001623953917076659968075953616376588277565852539710193389830845189142964067739755914234475103585456925860343281163249095692357209894775802122414678769351789489164082093596165962881482753379838053831211757047361205134116699100788266411226925264848829175793392033260509909934181177456294528526576088208808687575491311681265290107819056057931394399395447089456561231217890493368530781928155315660193796375613202756194285775707825488987968202870238364858284159650411174943885396157939124895193213935483993155443086197442286512551132404758916269478183642782327791288175358779001995286808860180363290764396826714156858876644231045432791285804646267013919868322497519540202704559968253004562694332280757134397237762534122798389174584825470877568713711653008021206755948886241233954158812472442756825153537822199623821613793616786450821749953334577163911476722040430019069666320896434397695932074820266765223636570714312689151297938372108912799128557026213198973488232403166537963258645881236462886777044251660135484538695192362100367628214108034782978149858410351288335357488984785130490236665265969125627922564189433301433197074833518346581801898054716099569311540758965667580403877157875990775642363062736026033178580273577350857841626480779571658685112789154373512362817364563001217404144992685764018955521426124989683031656385059201672542061662380597098015142216191741417057840723411238335645501740579219933715192206402044171340196795824404119428517395021563070205617593570832763164551243191849339833798882765419543988885173907548884748291894456985434878409462667857963812799548557961021176166844311920056199442103666740101841857325641314225513709659390902575419801586346742359247910925722172655000164274015059945084697544035927109059654243142819937446839436848011310781979026220905017343917341087120243633726618217639630017619901261678560953478945237838951269317357194943430817086517563015816671141014504969163632262690058150907204735086446671202138643298881911451234447701131784564929253008567614356501262225451730235661041238412001110193745622580473813496899692585503113883349064741980418279813938630827945014754620989291892474100209918502803987969072446365725501640960665349331530107415072679123275389903864674671694097525887568324229882179995648846467932658806396987284498326720171286307697706667369298395142) (instOfNatNat (nat_lit 113001643580870988353213506889612511795913814045290159482069427520476889071207725949186385549479176930001623953917076659968075953616376588277565852539710193389830845189142964067739755914234475103585456925860343281163249095692357209894775802122414678769351789489164082093596165962881482753379838053831211757047361205134116699100788266411226925264848829175793392033260509909934181177456294528526576088208808687575491311681265290107819056057931394399395447089456561231217890493368530781928155315660193796375613202756194285775707825488987968202870238364858284159650411174943885396157939124895193213935483993155443086197442286512551132404758916269478183642782327791288175358779001995286808860180363290764396826714156858876644231045432791285804646267013919868322497519540202704559968253004562694332280757134397237762534122798389174584825470877568713711653008021206755948886241233954158812472442756825153537822199623821613793616786450821749953334577163911476722040430019069666320896434397695932074820266765223636570714312689151297938372108912799128557026213198973488232403166537963258645881236462886777044251660135484538695192362100367628214108034782978149858410351288335357488984785130490236665265969125627922564189433301433197074833518346581801898054716099569311540758965667580403877157875990775642363062736026033178580273577350857841626480779571658685112789154373512362817364563001217404144992685764018955521426124989683031656385059201672542061662380597098015142216191741417057840723411238335645501740579219933715192206402044171340196795824404119428517395021563070205617593570832763164551243191849339833798882765419543988885173907548884748291894456985434878409462667857963812799548557961021176166844311920056199442103666740101841857325641314225513709659390902575419801586346742359247910925722172655000164274015059945084697544035927109059654243142819937446839436848011310781979026220905017343917341087120243633726618217639630017619901261678560953478945237838951269317357194943430817086517563015816671141014504969163632262690058150907204735086446671202138643298881911451234447701131784564929253008567614356501262225451730235661041238412001110193745622580473813496899692585503113883349064741980418279813938630827945014754620989291892474100209918502803987969072446365725501640960665349331530107415072679123275389903864674671694097525887568324229882179995648846467932658806396987284498326720171286307697706667369298395142)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece573_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece573_q852_oai
