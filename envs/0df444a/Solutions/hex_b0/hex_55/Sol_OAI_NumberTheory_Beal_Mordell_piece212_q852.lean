-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece212_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:21.886369+00:00
-- url     : https://prove2.me/submissions/775ec6f6-06af-455a-b300-936e9b6098f1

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
private theorem piece212_q852_oai : Chunk 7550021064 7550613996 :=
  certify 0x72f807b8d8a3d0772b8a05a35efae66f8f687dbc702075012c3aadcb770820605c0f49b31527f4a51409b13b6088a01a7c8098e05d4c16bf6840f5cd6f140cf1cdf1ff801d4927e066e1dc6d7400212c1040aa0999dad021e994e6281ab9aceadb52d995041030e3391afa072c6a12180fc79fd81985e9a2541026aff831d46bebf25820604fa5e197ab5bd63dc4b02a46b13df43feb61c82015dc185e97ab224e40996fa8fe8d4adb07605f0356f2de32c112f40e05f11aedb23e15c810f78c51bf08eec23211c0d6ffb0e7e767c70760597ca3b207016285bbd240b2f53cd7c7c798812226033927c1603902b543b77ba35d55dd8177115de0f9b84e4dd0c0b8fce9af1f1004a76057ccb7f76f80102b9a9240b0db673358bdb66064243e953f5d83cbb03a6f718572a02c7dd81346ba03745570ed0fc0c962d94979a6eda815f9d44f2636e574354501e2f54b34aa01fb7206b60192a397d692be057340daf5a0b279ef0197605406c355f4e51bf7f4302fa44c5f611c3f072041ca854310560bfecc302b645010408b3ed37a04be48e4b7d5242e1243029b143449cf34e24ce8a059a25907ebe7487057140c58f9d6b7e6c57d03a28168da84adaca8225341024730c085ac65e1cd2181359a08b2b5057756f91c0d260fc4bf2b28410d6280a28b974fd6ee13484100f81024d6d3e5733a820430fb53c1430d780f5c702b2ddeefac5897ff148a0500c52049e099a36ff470284d5454df1a15c38e89205230b195aabb5952f40d9ab74af797fc35eee280fb381ba1b6e0104f491c09de2ac0dbb601c85d68e07545ed17efd1685a1ac7026866de9cb53f8e51c39205cd681f8b963a0e8d5140a907e0f7fc5441c4148e0509596e46cb5789d7040c4c23b54abcb6dc00224807e85c6e26c11417d711c0ac5ebfb0bdcfa31e76a4804629fab66c9406bdc51c09d341991de0c7f0334796037fe02c52ef78ba500d240a11f004732ad9ce612280f1e996cc8b71a91168c90237b9ea671c6a0d284b920614861d3515682a76914098293406163119b1ef296038da4708e9df4750c31404daad5073807a24006281c919104df50218ef2d4901efd47cdffa47ab1e3b25815ecfaf0d0c7efef3dd72c071c9c691f5363b0324e481f41abd4d7f480382884902448047bbee44980eea380a1925395a85c0eabd6c90319a63165f548c386d49204297c65c6fb30f3b5dd240910b7ca8de2e3ee8a08e011299c9b7a6ac1e55b3240c671197cf765a4a2eb39604527a30f5b7b1dad76a4b023fc738b078285e15efa5807c52fb6f91148b93a1b2c0a0edf4777f190fea6766680407e3e8c7769e27511490287e8eca41c2ee2c03349a04de3358bf9f6ed9b39140cc54eb4a29d0a606fa24809555bd46bb608d40d11c03d3ad5b5dff47c7be8603dab30274d939e81f85f3400129cc67c9af68309be4808d09d3f1c36074f750c0370abd0805a951ae89096004ce6b908db44395caf2409d1bb927fffb213f4119603b5494b12f7456474e470277d43db19828f1178202f88c3307b4d447cd1fcb01d5fcf10e6c1e83c52a39a0557458d3966ea173d2d240c9c85de0f8fbdf7d248e05e224a145b4ab1cbdc44b02b5791059900093b6e39202aa86a9efff6f66e0f04b03cbb5f18393f79a3cf7a581d6afc283e067f3126872c02c74da560ca5e794d2796038c80ab5fb28ceca7914b02a78f2b433c97321f822580f47127b08a7377a721dcd01b37397d9dcfe149dfb59a06f7a810b4d4754db1f9240876265939d90916d228e06308ff068f7bab97a35cb023a4da11fad6b8b60f9b9a040076400176ed41be88517606324924096bf5790eb431cb65f5a680934cb93cbd0bbf1f084902b5403f3fa9f1bd45e1819b02ef841dd3185394c901361ef3a4e05f39b1f6381a4aae4bee39caa8ebf1c09a578c765e34c66d4b4960459d19154e127ca0e15240de58d275dd1fc8a0368e01a4dd4cde1e40f8a071408011d800f87ffe67ffe3800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7550021064) (instOfNatNat (nat_lit 7550021064))) (@OfNat.ofNat Nat (nat_lit 7550613996) (instOfNatNat (nat_lit 7550613996))) (@OfNat.ofNat Nat (nat_lit 22644888272751775149852681089001936170455101300009366709331067686221882358627479744526572170734585682951927839916049353555952939488226135974504584646466565022152102117040436554428773109193185241107969169051236440181908770016252547742631085221023794965730373962560890826136514340718382865946276870838395519542226958700693793129503848698033819056592314836402830394915360031530017797735741522540530922235070106144211965139160376878695680199935722205920994960066245546905180843083548021866098075400281038320301439522311421490869036119549446692897160762332239116959105358491079276550642447961303507104548353825908922051196023405780463915817394361764956212599996553733042908322706009081130308051499282314637832007527362920055434196160174383693089450530244356562916569490703857108702170576322245289819323296639432399966198564745082511725332088742893179389024445367509620392627755809077510244522328706283812651103300478639003105574633078670042521478754494066501502099507684924955067378166221992970323001393037200356610776013948355362481182980661644084769997726683226704172853956378020263612344533726720207153800828482893151807325715552731098388122393542194586526685570284977720948258078803865395000553272057243415883213236015607320714496696791841913812765140651059074106044142943794047189019993735992802292700631746003831223129555754808914112915771451351901989764830540534094408731072054957573903784489167634253010709537759458836160602541390452521239577027864038348066203523168220324890432901997009887561705239607389162592499564844540011569000543274719397891870816086805724814977721561021549855829037809433332565601675191386489319502784091199847541473593875291995758572492723770134031765678148139554676982293835201954793874418914928029428973298033007727776747632737619265138624014005562395691302157693194735494944074249915621636268598695625010096804803174413433343976533934317710318139616004931608499674291633441385371356760503980664739347042398361290097264224614244199087246080766248600479926518882526511168947111682972246872865887351082426502271181414431347663868409687888430797585521858255371868511336264466150189876433874682171852734470238496741215156555841525001324228971702828782044516687081070383698804196183445085848855228007169443918642305980048418963923841434204271842871339729284212433099373098817059008523181221346563252176264297645291687598036981576794977833758030833590354958966826982756005070756130977655195290614838696880246015720012206033361401596502787722311833209393635336503909796310573943924403795984477909210146171485270183661272324360286130361026469965150317963880521749930646389233543776521113717811381433442323249451663654893342316230275509788571519785326231104592050955605971349073908720204985663619915525173298218873372332391324579247075787723081489664503614535906004608962168088865111124115935070436337313386500300513423616683305492559443319187080710346818641749152198401637992141021217147569087818562225337755808920579413419752727999267641453762874738287941343216540872106428397306060118917102595277850830889455885326640310051608198810070389887684308872234282357882274724417194125947798695822528666326573569117935812509233262648117528409022178528678534426971874984027499425739565789590972119432155984337903748834693795223703687959459926402816556314152219457786735043205391329425853366141061414551159875623949547481000983519347387413801937296237895837719503126447873758787017032186727682475148354295554799823679794368810881809243490481590015278852494570553345) (instOfNatNat (nat_lit 22644888272751775149852681089001936170455101300009366709331067686221882358627479744526572170734585682951927839916049353555952939488226135974504584646466565022152102117040436554428773109193185241107969169051236440181908770016252547742631085221023794965730373962560890826136514340718382865946276870838395519542226958700693793129503848698033819056592314836402830394915360031530017797735741522540530922235070106144211965139160376878695680199935722205920994960066245546905180843083548021866098075400281038320301439522311421490869036119549446692897160762332239116959105358491079276550642447961303507104548353825908922051196023405780463915817394361764956212599996553733042908322706009081130308051499282314637832007527362920055434196160174383693089450530244356562916569490703857108702170576322245289819323296639432399966198564745082511725332088742893179389024445367509620392627755809077510244522328706283812651103300478639003105574633078670042521478754494066501502099507684924955067378166221992970323001393037200356610776013948355362481182980661644084769997726683226704172853956378020263612344533726720207153800828482893151807325715552731098388122393542194586526685570284977720948258078803865395000553272057243415883213236015607320714496696791841913812765140651059074106044142943794047189019993735992802292700631746003831223129555754808914112915771451351901989764830540534094408731072054957573903784489167634253010709537759458836160602541390452521239577027864038348066203523168220324890432901997009887561705239607389162592499564844540011569000543274719397891870816086805724814977721561021549855829037809433332565601675191386489319502784091199847541473593875291995758572492723770134031765678148139554676982293835201954793874418914928029428973298033007727776747632737619265138624014005562395691302157693194735494944074249915621636268598695625010096804803174413433343976533934317710318139616004931608499674291633441385371356760503980664739347042398361290097264224614244199087246080766248600479926518882526511168947111682972246872865887351082426502271181414431347663868409687888430797585521858255371868511336264466150189876433874682171852734470238496741215156555841525001324228971702828782044516687081070383698804196183445085848855228007169443918642305980048418963923841434204271842871339729284212433099373098817059008523181221346563252176264297645291687598036981576794977833758030833590354958966826982756005070756130977655195290614838696880246015720012206033361401596502787722311833209393635336503909796310573943924403795984477909210146171485270183661272324360286130361026469965150317963880521749930646389233543776521113717811381433442323249451663654893342316230275509788571519785326231104592050955605971349073908720204985663619915525173298218873372332391324579247075787723081489664503614535906004608962168088865111124115935070436337313386500300513423616683305492559443319187080710346818641749152198401637992141021217147569087818562225337755808920579413419752727999267641453762874738287941343216540872106428397306060118917102595277850830889455885326640310051608198810070389887684308872234282357882274724417194125947798695822528666326573569117935812509233262648117528409022178528678534426971874984027499425739565789590972119432155984337903748834693795223703687959459926402816556314152219457786735043205391329425853366141061414551159875623949547481000983519347387413801937296237895837719503126447873758787017032186727682475148354295554799823679794368810881809243490481590015278852494570553345)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece212_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece212_q852_oai
