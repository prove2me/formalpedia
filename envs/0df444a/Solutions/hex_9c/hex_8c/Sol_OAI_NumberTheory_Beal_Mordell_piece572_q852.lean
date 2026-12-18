-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece572_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:07.517534+00:00
-- url     : https://prove2.me/submissions/37c39f67-7269-4574-85c2-8dda979a9b5b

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
private theorem piece572_q852_oai : Chunk 27048752276 27063478744 :=
  certify 0x1a5dbaf58b4ee696e0245f658f8a90131af40c2951436f96c0f67e080a48b429e5a967bebd029ae51bb76f22ad9478a0184a80dd405ff90bb009fded6f17d6c4baad6658010e3da40631fae842ef88f5c038b242f04cfaa16dee3d2c6e4663b5d671bccb00743be9c68a0ee9cdf80c0c060600fd90b77c4a391e93040321c1764327963d598d401ae060e18bfa78f54b2eb1622a8f873f0030b820062a3b8f365eac6f0666b05700f42d5552a8d50cdd7614513b089b320377a31c04e44d9876f4d6c000c3ffff8f169378c87ea9fe991cb00b99e99685c8a5459bf9204a65e5cc067f76d384c70043eef4fd74deea6c61811b8a17d9c2b7a39b70c07aadb8f8db59c9f0512a68019000be9a7484d3efc03d18937deb79a4b5341929ae01efd6ae0c75158cbafc7d3e57eb2914cbaaa1804c68d2503ce34f0d721754c0e2b9be314008765dc001abfffe826a74c0bd2947f3bf01d68973b8289c299d803c8aa0e61466c053925cd00301357c5d5dc3a7df8100066ffff402debff16cfb29929d32c0bd9654e3460eefb442e481efd522adfc253be3ec5031777ab7ead5862c6f8a033bae84b9859d0a73b1404cfb090eee48b30268607e348917f65b0c0184d240c0cc96f40c0185276020b8ee53cb97cd51d17240f2416cd9d949c26e0189b64477f0e1a336162c4d7009107355e62b8169e40018bfffc7b3aefc20ecfb7ab80acb0234d8e1afeaa600dce6381b0ed316e9dfae224bdc903e76e2df7ded3e888a8a045d94995defa7af2bf00c06886eb9b9a808f82070ee8de9e461f543bf034ccfcce96383ade7a18107e20a5105e73adc05f867e18cafd6ac3e0814699ba7992a8263902c46df902b2927f36c892017d3a9f717399698f40cc9514826503156ff8602fd1137f97b2a72e4012f7a2863ec1e211eb8e06aff6c3edbf34083b036d4cf74eb7a3f71e715f0a8fd4cd0b89eca33e66bda16b1958024ab9d81c4649be681845fed22ccd1b0ee000bdfffdbdf6f14ac25487a2b5792004b95e178c34c0f4f2c7005e3ff9bf72fe4ae5f810005cfffe96ec8f51419004db835c900cca2f11ab4f7e9e670e581840a1883898360ef3cf2c0c14bdb48a85211471a996012add424886f82cdbf0099367344e9bdeaa04a381d29733a2c553e3f170c0cb9570e4e4acc9d058601d3beaeb6bd29a71c430178deb3f732e6e69df807266e1a51159ad854102c895b298b7515ddd8075ba9e4972c0ef4f6dc9003c4e43c081d97518b8a0785e3422fcb63d7a57f10d50ed26caacfc48edb96afdf56119b0d1987d7ba88122febd7001b7cfbc3c2832f71edd586ea96b08f7a0f0406994cd23741ac980da280081d884b49257048dc502000b1fffc894bbcdde768a3f17ab658054319a4b51dad3111d49003b910f59fc8f4214b8a0055a78a05db30dd2f408002b80004800037fffa80006800048000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 27048752276) (instOfNatNat (nat_lit 27048752276))) (@OfNat.ofNat Nat (nat_lit 27063478744) (instOfNatNat (nat_lit 27063478744))) (@OfNat.ofNat Nat (nat_lit 641342928057821416037703757907911272460672737586549765154161695836236009583042442631613514669285708044883213759765120949495009692592203219687291246996693632028237597357309311674166494026879455002217962339665016481617541769178214112694736959972735774758389485708581272252887671358579317299554773378466571696632965867010725613328738898730843989661279553632642268816668009273768084507338660554970172552868417840254876110324505239676369443633172145079199486102256868155048589476695184153042027432095783333420099732512083445669926092931780001492898176353901356822048679957891546437825026607849350076828887188644922633532335797857622429133931210805215984851549818541583488272834386072342338611773798403294128494279272935771195925855129933908758243222656472109360978998990754010225604976906273713900418424834707932562245770820718969135388709742654983861916313843537531654910271997054457374104411255315450957731033776816604374758745450528339695611391642094065871037608328366037622783321920281863369103237377235790374668680010786537091794482305680622759429316875788367270630273764748854962948551381541342204938164084472196294580143848378775823683025102546950166891763895928230542139313470580418084723307057014193768349807817542029301845937745471030901541648112729572320665576822024937055449287624248495997894006174809542657392282663459537128956048298582131082301035589831386256421393439940507505835997392249501859803045425413622313216287234674205156889182613128122236870015101160667689469574496781424714709639269578003785305365069476870482381171204173152642812341372073971411117815834656992503332271192909500310230276651192342404085197244931990555706520731767775084291762725140296373902949867609577441338977282576395507053817597783069201912291966396405750073239172190094412549334406199302256466153790107479743574568885516692986229306963480526785426671432911023815314506459701759010875862383721191371579542425563679299285056970663993553791956685426422235134282750945621118400164913935069664519705416052416852050560254558158445274615225653543340613030471104770480494245335737679972826022390022541073081432584033206925969457964731795237121127519968083968024632040067064760417354145256335633962641669786840598252410693712767299053705689924357228154929232003857000119622987599573238186187437109766465705267762629165347749825991660151085307707992895159609763415038732497300914435242312946309729738325230461687985251906200776328370181226112411036196874919248214599058484351760241382288372115144655605716654402872748538990166022) (instOfNatNat (nat_lit 641342928057821416037703757907911272460672737586549765154161695836236009583042442631613514669285708044883213759765120949495009692592203219687291246996693632028237597357309311674166494026879455002217962339665016481617541769178214112694736959972735774758389485708581272252887671358579317299554773378466571696632965867010725613328738898730843989661279553632642268816668009273768084507338660554970172552868417840254876110324505239676369443633172145079199486102256868155048589476695184153042027432095783333420099732512083445669926092931780001492898176353901356822048679957891546437825026607849350076828887188644922633532335797857622429133931210805215984851549818541583488272834386072342338611773798403294128494279272935771195925855129933908758243222656472109360978998990754010225604976906273713900418424834707932562245770820718969135388709742654983861916313843537531654910271997054457374104411255315450957731033776816604374758745450528339695611391642094065871037608328366037622783321920281863369103237377235790374668680010786537091794482305680622759429316875788367270630273764748854962948551381541342204938164084472196294580143848378775823683025102546950166891763895928230542139313470580418084723307057014193768349807817542029301845937745471030901541648112729572320665576822024937055449287624248495997894006174809542657392282663459537128956048298582131082301035589831386256421393439940507505835997392249501859803045425413622313216287234674205156889182613128122236870015101160667689469574496781424714709639269578003785305365069476870482381171204173152642812341372073971411117815834656992503332271192909500310230276651192342404085197244931990555706520731767775084291762725140296373902949867609577441338977282576395507053817597783069201912291966396405750073239172190094412549334406199302256466153790107479743574568885516692986229306963480526785426671432911023815314506459701759010875862383721191371579542425563679299285056970663993553791956685426422235134282750945621118400164913935069664519705416052416852050560254558158445274615225653543340613030471104770480494245335737679972826022390022541073081432584033206925969457964731795237121127519968083968024632040067064760417354145256335633962641669786840598252410693712767299053705689924357228154929232003857000119622987599573238186187437109766465705267762629165347749825991660151085307707992895159609763415038732497300914435242312946309729738325230461687985251906200776328370181226112411036196874919248214599058484351760241382288372115144655605716654402872748538990166022)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece572_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece572_q852_oai
