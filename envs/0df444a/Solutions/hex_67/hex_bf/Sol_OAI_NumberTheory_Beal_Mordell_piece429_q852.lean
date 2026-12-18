-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece429_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:18.666753+00:00
-- url     : https://prove2.me/submissions/d5f00b79-876c-4313-9b36-d8222f245380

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
private theorem piece429_q852_oai : Chunk 15506904972 15511652560 :=
  certify 0xe8c67529f4960465f02734031063ca06d5f4adc80e0c0812c1cb771a95db6ec81a691c0627a48223340297e734312fc33e67e01fa6d8453dd817382a4a8d302913325727f4fea71ea57981fa719e08a1accf34006943251d1735da05ffb3098e7897b1bf012e225903764cffa856841aa07b3dad63954646d3ac8a2b6172b68f7f5986062e19458bfc2d12bb011d647a45ca4fe49f5665804aa68f6f069b1ed523ee173421a6b7e076f229a26d9ffad403a228d05793aece94228194c213ded728b191aef7058e1fe2e88709a019cefe89dba4fd65d040da0c88c829fa69f051cbd7ac3da6ff1de7b473d13be1140b4ed8a22a3335ba60115677aa00db1f56451b5ebce3ce7729b5ac162f12c1d99481cc9507ca6cb2c352334f62713ce43a62f192480dfd59217fa9ad3e44244f136aa99418606cd8577b2fa28cb0cd9e71d633624173ef0d5195fc8e8d47846b9b3152cc53d1ed2dd500c8bce88e2c05779d555d0b48c20f4110f18dc018bb50d154d91d722396222ad2bec8830c303cfb904171d35c77c4e51dd90b38aa2dd2c0e93b05db07c992b2fd965bdb454b1bdd5deb404d1da013b6d2cc91fa3c84d8c165e54c3ae0131c1298b4f13cae3fc0034d72f29e9eec19fce825ce858bc26c9427ba326230c7714b7f21e3c4df09e04c9604e9b2180c35d0606826c99879b4b0c8d6c70fd2d47d060477b1a541c5cb84e076c00c58d11185d9abf75ee827c94a28b616620f472b2a40c7c5b91f3250fcc30088b49a0de7516c00053fffc4002c3fffa8bf71d5a9161704b13f240745c1e14990cc3b57b16681a2ca151bb882560b78b2c0514badce9d34d2f14ea48147833b884a87b08f3fc900c042a4df1d22dc1e6638080e4e81d21c94cebbc500e0ac5a22041d329b78a0113652836a7d2b9ad0403f3326863f332aade081db77d4a0c4aedaaec09283289d1a9ddda80861c38db7c638f39009d240ffa03d3bd44b8a06848b49d894a29beb0173403594a7d96cfffccd36bc6a601f059b7c6b45686e3bc13100f89107fddb988e02729d97b24c2990c3da8703640b06a89eed9f1131c7e5cb8056d3819917b80e33c0c9dd96690d75eb12f8607c35850e3c969f7436464e9ea913b8471dc5a4833a011b484e30fcf7a24724047fbeb21514db1fbd69818ad94c088f140d87d82df207b155c81c3575feb1131daa36c5039ebcaa55248d67c799f988bfcc136710f9191034672f68adf664ebba82b62f9e001cca1035aecec37800567fff3800547fff1668d51dbb918234b7b46681279d4e7aa44628ece172c02d2d9d91555bbd00fd8e06e77199e74943ae3883cb0286d5838fcc2b9430e8a042ca426da36ebd3c4eb240135a47e942ee9f697b8e03ad7c93ac9aa08d2eb140df57d50a10c1209260813e344584bac410d3c31c08d338162a8e14d90058e03857396f9d86ea235714068833ee6576e4c5b6081abfd9ca67d0c7d1ab0c0800538002e7ffff7fff980004800028000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15506904972) (instOfNatNat (nat_lit 15506904972))) (@OfNat.ofNat Nat (nat_lit 15511652560) (instOfNatNat (nat_lit 15511652560))) (@OfNat.ofNat Nat (nat_lit 687478963999843818483068682045504424683058380765885728936317667600843107346897032853838812350537797966539590620364115028019239350504570968056034578242855862166907571180379528683270314717044076330725120258178541196843746153797332592787711354802456427831376948712755312966490861883323928075942200662398025532477353417950797266456670407335732455865612172939871415936950713570127658537103658463726137672236356321180821905212101221688274375194988373370138779155088319559372848123832641593608558692561787740100035026273505107707106342993496169558668243883300485383429163595352758832078243114444435024887083856783091861975308458016640646323864614813381830340294807769126808817699475840564803295840301150784231788568279405019036138918641001956646761131912900019534977381646816398939742876350593359477334490619639878438672432418794936949914246529367226188323183730352746608941093910963140153067728538635394939830938078343413106428727490365747316570752841021851619876554345008868257973773429186665283775432307026264045825866396152825795906597509920178927501758329784646738911388012875336678650769311076059152727596686433913151481098206547812248095343674395488142648106566075687415928349083618283479043167646649804381070234599194344814634097614708908652414175518430711490753965921224175961587969625957624909533793025854137497868972193295765195902768268187267231125623446955956993482477113944029663062949072758019783326040249379718585895169679555908992770837315385261830247028827743185503935737549330422879457301158140905197962001626773251425139574278258327729545870760095329892903889576394517034438976296991752426092337425833805691886054044228312302507569431781357620369317485508386277139160998836041603569314307205612218776420890665308207756457637036898380945828103514113275480052174901827546731338434978609113549583707951042907565663894811546002496493053125289071513824410630863827920005310194281332951402108586143425069287198991714892881117181879974433329585461308006676387371824382260669344490645321539683365256381207403822877905670037287371218707295257392943378625758899616172964528205828953861035318033911663079188599977847080590687507557894242692275844610970033674137998667273634998507421003834307212413671320299166881941830528172329012054439861812715826884314486457484077774437190753951332636755659985493998503489879975088154911630030950120767615136216200681755216222773789184854384511616622087045771682029134281683560043583673832325462461442577619376758731712582513389403809125138326803001683635953314792530550585298913221387725087542757411597855136183630065682235582963135481186166537429783674883) (instOfNatNat (nat_lit 687478963999843818483068682045504424683058380765885728936317667600843107346897032853838812350537797966539590620364115028019239350504570968056034578242855862166907571180379528683270314717044076330725120258178541196843746153797332592787711354802456427831376948712755312966490861883323928075942200662398025532477353417950797266456670407335732455865612172939871415936950713570127658537103658463726137672236356321180821905212101221688274375194988373370138779155088319559372848123832641593608558692561787740100035026273505107707106342993496169558668243883300485383429163595352758832078243114444435024887083856783091861975308458016640646323864614813381830340294807769126808817699475840564803295840301150784231788568279405019036138918641001956646761131912900019534977381646816398939742876350593359477334490619639878438672432418794936949914246529367226188323183730352746608941093910963140153067728538635394939830938078343413106428727490365747316570752841021851619876554345008868257973773429186665283775432307026264045825866396152825795906597509920178927501758329784646738911388012875336678650769311076059152727596686433913151481098206547812248095343674395488142648106566075687415928349083618283479043167646649804381070234599194344814634097614708908652414175518430711490753965921224175961587969625957624909533793025854137497868972193295765195902768268187267231125623446955956993482477113944029663062949072758019783326040249379718585895169679555908992770837315385261830247028827743185503935737549330422879457301158140905197962001626773251425139574278258327729545870760095329892903889576394517034438976296991752426092337425833805691886054044228312302507569431781357620369317485508386277139160998836041603569314307205612218776420890665308207756457637036898380945828103514113275480052174901827546731338434978609113549583707951042907565663894811546002496493053125289071513824410630863827920005310194281332951402108586143425069287198991714892881117181879974433329585461308006676387371824382260669344490645321539683365256381207403822877905670037287371218707295257392943378625758899616172964528205828953861035318033911663079188599977847080590687507557894242692275844610970033674137998667273634998507421003834307212413671320299166881941830528172329012054439861812715826884314486457484077774437190753951332636755659985493998503489879975088154911630030950120767615136216200681755216222773789184854384511616622087045771682029134281683560043583673832325462461442577619376758731712582513389403809125138326803001683635953314792530550585298913221387725087542757411597855136183630065682235582963135481186166537429783674883)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece429_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece429_q852_oai
