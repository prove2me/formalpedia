-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece328_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:42.521982+00:00
-- url     : https://prove2.me/submissions/b21366bc-bdf5-4acb-be8d-34eb14c5a8d0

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
private theorem piece328_q852_oai : Chunk 11442250152 11445624680 :=
  certify 0x304756aeefa95ecf74f1c0c92c9674ec51d639ffe48151cef6638eba0473ce94d035b9aeac1ca4ddbaaf9e58100042ffffb621bcd302ef82adc03178f55f97a3d18a0f8e05d8ce355a59b34b5f9acb02928324a77aa0114982079b118941d6685e3f0b240a296389d7e62244f941960481504953426c43c7c301d9f95dbe993a74be618163ef2a6437552946071c09260f48cd0da5a3de081a56d53b3326fd94bd02d9e00617622e9e75f818a303e72e3e5bff6fc0d2686d4db80359af7e05e3d8d26d45a705ef40c2e0a10fe77bc8d7606fe3c2b930b9c415bf026d290873d4b97a038203114dfa6a08db40bb040f9903db87364e48e08606fc64b246b957159ec3026a073d1ee6c1382d3e381ed261817f1817e16ac5023f11b2c7704b5d36a2381ded3c181b8ef90b1971c0b670feda096ca36e07629960b7299e04946c7014323913970ce4e601e38127519cddf99ab11072c90146871c3f60e5cd798204e3fff1a52e9d98d723240a2fefbd855fe3e08856481847bfff42fd8b4df171c022d21e0b466dbe49e7e48048e1ac47823a654afc0758bee75d72f7d3346196059d61712eff2b14cce3240a21655e0f0299c1bf6281b8d1f62b48f78f039e12c0f9fa6d04107b55ad878e0621dc02d8399bba93f140a4db5a68dff05b8a6864810014b000374e4b06821950ce5c054902ddc283b163a3a8488a381c14d68b5fc36aac810c0d9a15d6b03bd968f386053599a99de1b9664a7140c55587d1f5ba18d9a081ab20b7357e70e365c4502f5b313460617fcc5f812d32ced763afd92d545007ebecac80cd58e15f818278d8156daf9b02c103d96f5aab8efddef02181755bebd5d93f173b47c90193821b8a2583c2a17e381cd2957a7a865bb94ec5033d96247409cb59a14b9204a15d7462d962a9d2293340cb64227b0359fac7f78e070d3446ed827a0d53ddcb02002ae000bb6b91f7f5628b7ae1e181e60c08d9bb5170359d4902ca4f64332cb33b5c8039a0697abd4b7caedd3eec30093d8030e5de78edc82381b27af430fb9f173f86c902d5aad383b2072fa48207213fea88cf218b223c701bad0ee05f331f275f8a01f8d051881683515b040c7c6e582fce1a79be081da305dcf71d6164ec0ac1c82fab70ff3a4dbb9605b7a7246c2b3467dbf03b76b619027a7ffdd81c0c0e0603c5d69e4e113d2c23040c176b2a9f3755668986072af0e2a3c942b53a4301eac15b1f16913f55f81a94155666a727c1ccc503ce178d91e1036b9118a0578a3dbf650221abb0365f5d75e8a3041d582053ced19f3e8609ef4f3240ea8207e93c4404b97f8e03c48e5ef4d69c2ed09c70333c58202aded6c6e859207b3aeb6f9436c828cf140bef384e03fa94997d4a4813557739f8b05f5cec0b3a5b4557924d7ffa6281023dea2666159c3514ccd00e82881cc828485e878a0770bb28fc7f383cf1994b02002c2000fb0a50a5dca7160c7a6180c1229ad39dd4eccc2f1c0800b6800a87ffea7ffe480002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11442250152) (instOfNatNat (nat_lit 11442250152))) (@OfNat.ofNat Nat (nat_lit 11445624680) (instOfNatNat (nat_lit 11445624680))) (@OfNat.ofNat Nat (nat_lit 172376308819466530871366261662455593905623912143591378520677842500833507603157637266801903149315815705853729677703438845528831460092448250867376734382268908871171548580533915584591829975643745047728367015419746927522376998280628039811857598058246380521255931079773114435324636327696263469329907796961814662710763002776968586416477051103411667547461109379519662464256637590442427769311197383921357836643574827850095515508367804203184213762879335641287909290803275670525610190603714538076488896728486500274838288348710214347296044059510297630019423347990424787441940170066308533343157504197804557096591073938267001516418128736480912568122983781922298672440976627504628842161461427240085752356255958624335993253103199552221163543635106632402666804357938024712631202308570740412375965574981263440734121717814168219290216319047392604314829139717165286788339215171356587228303753921549231491644125910418747420662800939302603364375573169595435367889169547314450587768886116126950463076969492163661227065249610152211772658353808330155479848000804570321473541755913755095808982496428181867074877866867382545269693711548910627230179483310136191222487872748250674767378289037521847896337420100204822624522881758986297323102654144573203087956804861603342312896280942031309358820489938066925555752108972406707695812827911471539660881650410706039276810925657029992413824679643154874243842164396796580513726682098452903232083950301441290957497280259711485206669626438241903618891061169345931948820760376843468197530392319213999546465571334510333379675154153583996031364308820791509837901092010974702378687951169715520170072143693080532457487612831196118544945151387138465632653974829262910853785078532618756586800347112407190867783517940466260907278863540528945889401491712756386325307602645137655160947052349599300624716029375051172594448187037575512744741287923183603419712751885988335035176082018816405449535223457085107106789909619336050684720933553519216140697379705725516587704952488298258675109897707534876881040956038149655687407874821644497681937447797914883028407754401007010038447810357289012143104409795845369033140873635320635277235009381302853832007470682282931024957517212869025255947229708525852570828905507682192631426767341636432093779268312862165705439125918653352184847202325951148601821432256243130698739912983134949932646273036208854570764532054074106663825973600042294868165827974977803314704222064020520972132418179979225262625141117968927141778570544045477946254463903275805049383423325536122204702520455169625542906175336504475938421785814918330929071664681803213595168610455227330109256809652374986593665026) (instOfNatNat (nat_lit 172376308819466530871366261662455593905623912143591378520677842500833507603157637266801903149315815705853729677703438845528831460092448250867376734382268908871171548580533915584591829975643745047728367015419746927522376998280628039811857598058246380521255931079773114435324636327696263469329907796961814662710763002776968586416477051103411667547461109379519662464256637590442427769311197383921357836643574827850095515508367804203184213762879335641287909290803275670525610190603714538076488896728486500274838288348710214347296044059510297630019423347990424787441940170066308533343157504197804557096591073938267001516418128736480912568122983781922298672440976627504628842161461427240085752356255958624335993253103199552221163543635106632402666804357938024712631202308570740412375965574981263440734121717814168219290216319047392604314829139717165286788339215171356587228303753921549231491644125910418747420662800939302603364375573169595435367889169547314450587768886116126950463076969492163661227065249610152211772658353808330155479848000804570321473541755913755095808982496428181867074877866867382545269693711548910627230179483310136191222487872748250674767378289037521847896337420100204822624522881758986297323102654144573203087956804861603342312896280942031309358820489938066925555752108972406707695812827911471539660881650410706039276810925657029992413824679643154874243842164396796580513726682098452903232083950301441290957497280259711485206669626438241903618891061169345931948820760376843468197530392319213999546465571334510333379675154153583996031364308820791509837901092010974702378687951169715520170072143693080532457487612831196118544945151387138465632653974829262910853785078532618756586800347112407190867783517940466260907278863540528945889401491712756386325307602645137655160947052349599300624716029375051172594448187037575512744741287923183603419712751885988335035176082018816405449535223457085107106789909619336050684720933553519216140697379705725516587704952488298258675109897707534876881040956038149655687407874821644497681937447797914883028407754401007010038447810357289012143104409795845369033140873635320635277235009381302853832007470682282931024957517212869025255947229708525852570828905507682192631426767341636432093779268312862165705439125918653352184847202325951148601821432256243130698739912983134949932646273036208854570764532054074106663825973600042294868165827974977803314704222064020520972132418179979225262625141117968927141778570544045477946254463903275805049383423325536122204702520455169625542906175336504475938421785814918330929071664681803213595168610455227330109256809652374986593665026)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece328_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece328_q852_oai
