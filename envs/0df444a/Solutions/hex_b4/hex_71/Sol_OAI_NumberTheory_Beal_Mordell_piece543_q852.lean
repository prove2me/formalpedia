-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece543_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:08.211642+00:00
-- url     : https://prove2.me/submissions/6d3cf929-ce63-4b84-a6bb-41ff5dbf486f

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
private theorem piece543_q852_oai : Chunk 23338088476 26255993884 :=
  certify 0x18008280068800888006f8008e800767ffe47ffe0800017ffff800608005f8005e8005d8005b8005a80059800588005680055800548005380051800508004f8004e8004c8004b8004a80049800478004680045800448004280041800408003f8003d8003c8003b8003a8003880037800368003580033800321640c5cb0317e7c441e4805f932cb47541725d1dfcd008d6c0e21798dd3d911a5806db00b53d1b06d4e8a72c06e737eb3be9ee8579a59606bfac46bd28eaa888a0cb037163a68c226112446e92071e603d976cbe994e934b01f587ca793ee0423397e58198763bf906d0efa1d5c90230f1c51cb1fb8e8a3c92040021c001840026c001689aaffa475bcd456c8c700f26ee07241bea8e6e1809f5d8e355565560dbdf2c0d087be7888145798a5b960158eab785cd4cf4bbf0cb02817e14a59a34cb5b8207aed30b8aaae081ed71402084d13ab4c5906d38603f339ee7571608ce95c70151d81afbaad5583635e5819a9f477c383d60a2fc03d5c55787905969a0c5960274ea907b52625a1fd7cb00cd531f18a2217524ce381c0e12273b744273d6c500de56d69608fb9eaee180a0c028a87c396b5f79d46081b6327df761979944bac902bc262245b9c31b4da638036ee2eab6272a948d0c9020014a000ae00156000a3618b923efd27ad0638a061a2b64503357941043240db8a61d9e892e7f4b29960374dff7771126c44c68cb001930b420865b84b99792060a096667c2f0a2c8e3240f2229751db495e9a5aa48180ffa889af4e5eece11c01dfd5cf8045e08c2cd6480b2109568f2d30f6f54502d6831969a65491cdc6380729d6bdb4dcbf5c0fc026e5c4129fcccb1c236480b176e4fd8c79ff99cdc9035f140906d22958373e380b1a4478d8afa9a8efc07dcfb7b1dbee1d65968e06d20d4ef7a3410f1b0407f4f8719f9a28caa1d8e05aaa64cd14d21e249ac700c258cff4f1919c357e3805b3ec027abdd788430c01a1ef04dc01f58e79860441265e3c0ef88363f01eb4833a8c0e7990458a05d0f65bfda426a7db91405382373bf98b5a6ce08e0283020ce5ac1cff924f5698a022216019b900c820f43020754dfff370d631d81000af0004d000b1000466b77a63bf44642e978b2c07ab7d71dea72a782a279600d6cd683f69590e8c8c7018180abb773d46837418692c9031c1c8594ca142877a067bb47fe538f852181c7006ea04b224a7f973c779202e49d3440d2f5c06b90cb0205e999ef519048a45b920104aaf70588122c41c30093aaf29d9490b8aa6638062eec6ce879744383c500fb20c0dad095565bb99206794c89e727ce1f9c0c701fe84f69d6edcf1458201c191b705281a39679c700d02cfe1780408277a06553704ce359bcd59314051610323ab4a737dbb8e06e0a6f2b4b9aa63e3c300eb40dccf27ab503818a063e810db0cf37a5cbf0075c94e7b848027f5f8101a9e7114fb469db70c02088f7b72e70c06e60805c086c638b24366d4c50249bde66be8012f7df80801330ede8bc6bbafc05a5954dda047a81858601e80d160e668deca8314019c07d091d7959ade081e6df0cfb0018318b30c0506017ceefe5319bc699bf0245884d2ff259f8dd8048f37f2519bd53c5f0c080059800218002a8000f80006800048000880005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23338088476) (instOfNatNat (nat_lit 23338088476))) (@OfNat.ofNat Nat (nat_lit 26255993884) (instOfNatNat (nat_lit 26255993884))) (@OfNat.ofNat Nat (nat_lit 34060123635724827345564838361231021337814521948516393906752038831421877516870405312121555850627308642649443203538521386251669065178664451338712787937732432672635933752760772934271950341106264669026436495507781732358410322314656092375245196181469485537622436571495631842599027010573662651849989037369354235835930993729504590382656699262243795721215005394728979251029617621713578429821109853957786048444635452841670578860754285138450876902260103270154347798785567224856673030862696949217024193054599636085120184837896145221176106943212770347307865608656652682931455021121713669769313446562922843699918109120903195404782508698704013337439085923443725027332463719585291292475589668191413306719362286775690607581644986307705021524255673835893593928338231222713974571457897319629204167785421017287487134058937615313374300497858280528808134466265143305887892354602639869515303983950810612401761287697326236238029934625258311682103863237463234647403418546259347493091228966270272838879772088490716378813857334173915176941480260538371636674947434241567139569583350047878206419029611695185917121452351953441901009227858568034362166100745054427056972829091774369051561043684223025985389645795620371972034160328541579084550979287801273929554068109034727985610971861645806829448270523466632343361037455114494164566468225474372593142655965406890030763452619950583685572031736379823455347148591826706399680252422750578076607660226243413064500676722200136351251293826145621170262723160639983106024327017606556678069921640613020180886120091843993150120916316975444791250874139824102318166651511791469735318404508235701324242267913309506213128498480934619789699864164713997468717795294610310080445228591354456534247737058202495699995481407277616367137835981331591618395466067550010481870208777179055903850236998005905872661824909573771104542005437136391652685381340510089179638955807208406679171176609097526642514566786768100211194681584505433341881201514745583904981928861210607591370710844424803930102858555320531421187660812609532921529619707938922485051811094032720624426257755322678936096587592337899557631696982543377047847170959772148144502256309651316733498253701322705823047416280976881968872955941120113483047038785258244591372350094093623749090932249497844972180857767927576879093398101084094665764379260440354333754431669939538971339459093202282257919166239829700505704553280768084736281977121545650539075668894448930520458690355375376447943187764975299034202988863458970497424480136036383795423739823882021024727728589906413824298874633532293717519869773672245457453568335243365351108725397999037907015493976802940774024360258751954433306921219688293359791668130285085244266958864560700734388212804770480213800065359434650638398390024661506719431929925486590740839997865854723936580901703424296661759372309861019914877607204745486024038695994802256698933253) (instOfNatNat (nat_lit 34060123635724827345564838361231021337814521948516393906752038831421877516870405312121555850627308642649443203538521386251669065178664451338712787937732432672635933752760772934271950341106264669026436495507781732358410322314656092375245196181469485537622436571495631842599027010573662651849989037369354235835930993729504590382656699262243795721215005394728979251029617621713578429821109853957786048444635452841670578860754285138450876902260103270154347798785567224856673030862696949217024193054599636085120184837896145221176106943212770347307865608656652682931455021121713669769313446562922843699918109120903195404782508698704013337439085923443725027332463719585291292475589668191413306719362286775690607581644986307705021524255673835893593928338231222713974571457897319629204167785421017287487134058937615313374300497858280528808134466265143305887892354602639869515303983950810612401761287697326236238029934625258311682103863237463234647403418546259347493091228966270272838879772088490716378813857334173915176941480260538371636674947434241567139569583350047878206419029611695185917121452351953441901009227858568034362166100745054427056972829091774369051561043684223025985389645795620371972034160328541579084550979287801273929554068109034727985610971861645806829448270523466632343361037455114494164566468225474372593142655965406890030763452619950583685572031736379823455347148591826706399680252422750578076607660226243413064500676722200136351251293826145621170262723160639983106024327017606556678069921640613020180886120091843993150120916316975444791250874139824102318166651511791469735318404508235701324242267913309506213128498480934619789699864164713997468717795294610310080445228591354456534247737058202495699995481407277616367137835981331591618395466067550010481870208777179055903850236998005905872661824909573771104542005437136391652685381340510089179638955807208406679171176609097526642514566786768100211194681584505433341881201514745583904981928861210607591370710844424803930102858555320531421187660812609532921529619707938922485051811094032720624426257755322678936096587592337899557631696982543377047847170959772148144502256309651316733498253701322705823047416280976881968872955941120113483047038785258244591372350094093623749090932249497844972180857767927576879093398101084094665764379260440354333754431669939538971339459093202282257919166239829700505704553280768084736281977121545650539075668894448930520458690355375376447943187764975299034202988863458970497424480136036383795423739823882021024727728589906413824298874633532293717519869773672245457453568335243365351108725397999037907015493976802940774024360258751954433306921219688293359791668130285085244266958864560700734388212804770480213800065359434650638398390024661506719431929925486590740839997865854723936580901703424296661759372309861019914877607204745486024038695994802256698933253)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece543_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece543_q852_oai
