-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece366_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:58.988013+00:00
-- url     : https://prove2.me/submissions/d027f8ab-9d65-4be5-b635-73b396152c07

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
private theorem piece366_q852_oai : Chunk 11620056212 11621861128 :=
  certify 0x4318c342e93043251f807fba802a3c5c209a1a987596c04f997a0e042b0ac75fbbb5b1907a005c21d4301818048c54935c4851adbd1094be7558f5fba675108a604f3b1b2f32fe2c36f5761b2165a22dcff1eb9e7804222f297b8d8e8c49a13d4c056837a1477a6c5dc764261a53c85b6464ec047e375ac3e0a5f1c805af3f1b1fca7a96a1a92c03af5052777bd31a7496d6e5760db0b7d3ba52c027e217cf9c6828167e06dee1558ac15695d141240243c5465561d80207e02b07aa707d65f2eae43032d4acbb2ac0b9f1d805837fd5ea4beb12c225694c0d382008db541186e3f1037cd8456960b50c068df403773535b9760151148c34aaf16d35cdef53000f49dab0802961b9879f8015ebdf7bb35c4b00ea56cd945d41a921f80568d45171a56f2956f67b45901b50d67ab749f1db1878ef6b40bd9e3c4b01b50d67ab749a3927671fcfb9d1b7bb053400eb7ebb15c8b0f73b860120ed36bbfb7bad7dded4f00e2fa5e6ccc2561a9ee3efbf21692f3cbf39340cbca46e11ea0587c7e00f0a5a6cdbdb25658da89440db96874f80e45d9b53fcc084e9d77f985d240637d03d040fddef1e080a0c057b58dd96cc5674a0c05058a64a428acbd615483f0055e787a75faa444c44bb58b2067e56a150caeded3c8002e8000c778c4a916941ceab76ce6819766a49c78600251d45024a87c77b59e284cb3a2580be246a9bd4817bb510c090b490f20edcf82ce58e04b6939984d25c4d63547029d654598c6e4fe4538a02fe58c441a4ee3bedd14045d2e1fdf88ef29ef860358e12bc1140f226bc30146d1531dec0761e91699a00c8e1a60f9c3bfbef402a7f55e47c439ecd7e01e72b3aae86ee9a60fc701ff12a17975dda472030b4fd1d5a41d7290a32406a1bdad8f9227a2f7e011c75ff2fc8ca0a65d71835401ad129fb0f547c1a793a01be5615caf752c03e4f64ba551c3d2bda06476c806b83555c080ebbe7dafc1c1ce17d311649960003c5ba4817050c3bf00b259702edb607fa1cc59a038735a5520049633b04032884a5800c6f9d117e16e4ee817ea634efb5ebe0b8fc4b582708476007d9c57da20022de7575bcdec35c3d02d7ca43bd78b0e896060b2466b152556f0bf0086c2f6dd2a16a95aab1e780e505cd22fa06bb33b161596a24c8619a32a68003c4e1afdedbaccdedb18616c013b19d0c4192dd575f0d1a5027fa8d7bafb61eaef6402a11a73e35865ddc0045c00052c7b944ef79d72fc4b7240946bcc26abea7064e38e07017e2e6f549dcfe6d92404a3f0ff4ef6eded19ab9604bf5f0b6cd30e48c3f03329b138a82163ee308a04c3b35b3efa9b8a94992402beba3f885508d8320812356175b98532f50944901f895e4d4f363ac4be1807b54b7d308715ba03c5017747d3d161d8b506b238180fe078169cf5a52c100be6a50b65b20ebe1f8133e760c1fa6c87fa90c0cd97f90a76a24b1c81ef235071a48fbd06410142f69f1ba5c69ba88203657975d343ed123a4302cd8c6cefb823593c820605887a4ae0b12bdbf007bf21f247aabd223702580c53db74b6edd57a9abf2c031b68c13282600fa7e015fb2dbe051241a667124053f661af8070fb487e018004f50e3b2e9f67c301ecd41164757cff77a029288376ba71b88e40c32de108772b5da806d33b3087af4e17984500fb984f565ed2413a42c70aa01c1b0532143b4d83af8e1364732899aa654c6380434157974f2831e3d01ca3605a0361c82acf80278089dfaed7d457ad3ab0c03d92326bd50965b589e1f1ae01f53b709cfc66a6e3c316e20fdf6926055fc8e019765b44cf4173199040380eb804f679f3b38749604a8acabcd0a658d398008980023800088000480003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11620056212) (instOfNatNat (nat_lit 11620056212))) (@OfNat.ofNat Nat (nat_lit 11621861128) (instOfNatNat (nat_lit 11621861128))) (@OfNat.ofNat Nat (nat_lit 7383374025956603186295648235239024451298395741617051882863844218141909086294525315375685436735304702273044773394359158016817022022176415937231769903060908308371318157846361267507303823406375107086734646767595946148292184583935681266238848457570656930666616347341988326750187141453585146716882403594805122948682943207257465330102716324473231704500517652556922994787686467987010413546148203404722226264922553512943996470248460069912498820849825030323108293546570289021772827171396065050246033314706033858628506621961176459165318115118974123811181499387882652554813670443589344020396055306994008057172366438210875242528530832907712479832850672667313753238743185403956165993152205981957082794525013595010624799702119440826504231548522482726029292586558064567587716949966142655614162979016592530537856893275075698622598660559001400480698663395142139946687896045623317457091667167058247408686496292771784540671629621279742525256813226782884931051164925392632129302060540257025183989008819741614023280371447067114641939414449460279430943694502262126688889054297621760760461862884183192947639675928007632043448723809283956717541444280525736589874765304445364629516946839953667242199468619302552949699479085433014917176229339583164778011513534179252265550098224662619203596719136087496986770802848162070707393684273287413486247981951806061383241075463322058529294587576021360268194065115002009617435821210986605269528941294128931788635005043617346852504759601327410300956228910404094240748555144826539166565225862624845743438816960222850361933901879505718976929125784850428332842010967615590092682536993439792393339335436756373537388360028731969634390079601835052917834895971264608838334167291935102362252865395248768879628769113362379718013318211911851438812699872310494225636558324872733737663423483359485060085657090590342329585590639640931501336456072301077933615931816279011542437257379692836757796734842099412671929310947699167260556982735722101031392080195984891462492608381853667004166721853584518173080353544146443682141474382598238508556729024833457562875846712345279262962419200949678869606807147504449528799884970672079296617480051321576436172860405695300595590204656235385389709705345262146185061636238296993608740396972757743300503277764578089513864177656051524553658912430582153631436401758632114511785708514644254296686210430103291663528329595919372112151458086359065169098001630776767875208496125861220977625486187767071828103996926135121606710059472641081923819329629526476866254458503757073616011645179785080232266239665177205806806065184685950509935609115287170452218480288009862900276846677334635844937837945313512176671543777049489798262460519973604433781353252535882082333721210447938536050255505495042772343931896748410718861019634480014335751422494001347789227091497251332939701865991399945868598555797419857154388060006187871845247187255886610538453542656090459009080031197921930414786324007519818678554516344761133942833241128771201590984869374244926975516820243040971120342344378450400489787151658195118552366776847355316737673661845440642691788404920050339549293336421131514270506398935743885888212589673222294784160398177715110758791518217703026560764698860786179440731629430453213019409184463495621052465154) (instOfNatNat (nat_lit 7383374025956603186295648235239024451298395741617051882863844218141909086294525315375685436735304702273044773394359158016817022022176415937231769903060908308371318157846361267507303823406375107086734646767595946148292184583935681266238848457570656930666616347341988326750187141453585146716882403594805122948682943207257465330102716324473231704500517652556922994787686467987010413546148203404722226264922553512943996470248460069912498820849825030323108293546570289021772827171396065050246033314706033858628506621961176459165318115118974123811181499387882652554813670443589344020396055306994008057172366438210875242528530832907712479832850672667313753238743185403956165993152205981957082794525013595010624799702119440826504231548522482726029292586558064567587716949966142655614162979016592530537856893275075698622598660559001400480698663395142139946687896045623317457091667167058247408686496292771784540671629621279742525256813226782884931051164925392632129302060540257025183989008819741614023280371447067114641939414449460279430943694502262126688889054297621760760461862884183192947639675928007632043448723809283956717541444280525736589874765304445364629516946839953667242199468619302552949699479085433014917176229339583164778011513534179252265550098224662619203596719136087496986770802848162070707393684273287413486247981951806061383241075463322058529294587576021360268194065115002009617435821210986605269528941294128931788635005043617346852504759601327410300956228910404094240748555144826539166565225862624845743438816960222850361933901879505718976929125784850428332842010967615590092682536993439792393339335436756373537388360028731969634390079601835052917834895971264608838334167291935102362252865395248768879628769113362379718013318211911851438812699872310494225636558324872733737663423483359485060085657090590342329585590639640931501336456072301077933615931816279011542437257379692836757796734842099412671929310947699167260556982735722101031392080195984891462492608381853667004166721853584518173080353544146443682141474382598238508556729024833457562875846712345279262962419200949678869606807147504449528799884970672079296617480051321576436172860405695300595590204656235385389709705345262146185061636238296993608740396972757743300503277764578089513864177656051524553658912430582153631436401758632114511785708514644254296686210430103291663528329595919372112151458086359065169098001630776767875208496125861220977625486187767071828103996926135121606710059472641081923819329629526476866254458503757073616011645179785080232266239665177205806806065184685950509935609115287170452218480288009862900276846677334635844937837945313512176671543777049489798262460519973604433781353252535882082333721210447938536050255505495042772343931896748410718861019634480014335751422494001347789227091497251332939701865991399945868598555797419857154388060006187871845247187255886610538453542656090459009080031197921930414786324007519818678554516344761133942833241128771201590984869374244926975516820243040971120342344378450400489787151658195118552366776847355316737673661845440642691788404920050339549293336421131514270506398935743885888212589673222294784160398177715110758791518217703026560764698860786179440731629430453213019409184463495621052465154)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece366_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece366_q852_oai
