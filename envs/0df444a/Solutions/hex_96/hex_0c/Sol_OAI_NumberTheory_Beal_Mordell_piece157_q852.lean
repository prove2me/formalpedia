-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece157_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:53.093153+00:00
-- url     : https://prove2.me/submissions/64e9f686-9313-4524-bee2-3e87442e8b3d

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
private theorem piece157_q852_oai : Chunk 3814968261 3815248852 :=
  certify 0xeadd9054a76e9cc39ae1cf0304158a830597c3a4c82e781b8236a7ae8e7b4abd51c0bd0d393f50c63dcb0e28180f1a069567fd2684102c220738992bd2c5d80a11d20dfef6af0e31592b4c0cdeec5b30f17ef6dcab5e21d4936e81cc2a11f440fae7396d205b465a29a1a4f4b164d76cb72fcf025ff6e48c9bf599a89b1ca374bb7bdeb040dd655d6ad685562d5134d3bd439ae21747016707a8cb5154bc24b7f998f467c5c102fe36c78214922e7de59922ce9ddc3a73089b74054aeb3b0d221765fe41dd8307214c3083094fe99226e28d9e02a5759d86910bb2d0898974b38c0766afd98f380fb28c90162aec538f57839682597f06078303c181e0c0f060783a93a0735f0e5d07405310035cb67a3e86832e82ec05b97695d03c17fe0e2a6ad073f7af8d1017035569a7e73010777a046cdb4d03c171e0e2df06fd82bf699245b4a9a7e73010777a046cdb4d03c163e0f8b4f8accdd15e633ec05049f058b3a34b874903c155e0f8b4f8accdd15e633eb49d34ed266f03cec0f0520363fb52253ed53636f24077113b0809dd0d76578e07e2149bf60db8f0e40a94dcaf896182173d65187af1e5194268d15059fcbb456b58f4e70c1a2a8d64608dbfae0428a21fb405fbcd39af9acacef12bdf1786ae6cb675180dd6251ee6c19582ddf08130e8f33f02920619b269a6732ab6f17d2021df12fe3a38b235f27caeab24ce229917fc9fd07e2a6dc7a7e3806796be727aad0606830341817bb98f69f13e54c12694acd6e82bd1fc770dd8ef1c37ca15103417b6f2a910787db03dcc46ed4e82a173eceda2e50b9a8c4a54c0d05a9693c402b2ab11f3dc1f34071cc5bed723175343a281977dca498d8f552afc0c5b1de9037a7af820af27beb7224ca4dc53a1e75fcc20519b95b10938636bae2a781ba422d8077d466a543fb98b8fe97b66927ef00bae3c89ba331e01c529b500c31cdce0ab44d40a763f7f3ddc019076a81e75680219b546cb8c3ee84ef3a72f47979a1e8c2308904fc6f1fa119ce646594489c9f382d5c2e89e038a0f553002aace9a25bbae904d9af3519334e5ff381034cbd306355583e263b42b89a668e06799e2f054a6aedd066833bb02c2eda1ff6cb89f1abdbbc858532deff83626fa035f813e6989e8a0965506a07b0c2c6a137be581a22618363e547a5a30c03b885faf0950d1d9e818ee8dcd557bfe7fb8b9d875f1b4e0f119361673a03332db826cf57f967edac98a55406143fb19ece5056dcdf35ec7bfbbdf5ca1fb4bc39b284c63353632a44c50a26b4b67ae04cf2ef212c0ed67d52890e65d9d6ff35e1c2913169c4f26f83729e6767129babb4f353031abf67f8b1c09ddc6db31d145954dfbbdf9797b0b6c1be0dca799d9c4a6ea87de2953062089b7040f741f682104b95e6572ea0358d14f51c08634074ef4701d2c7a280be68b7ef82653b33d02e0dd9b092b39aee93c9d82b354eb13d0ce489dedaf1d0ab5a2d80b53133310b64f38aa804ad21c6973d9934eedfe837cf0f325c48e5da7daa3d7fb369253ece67aa841b7e7ad01fcd22fa1529e064e57bc4aa0f2ed6d0b64e7837d6980ad293bf37cf3592d36fc060a54877ec1de16b9c4a7e0111bcd1ddaca2db18c66436d461652a8710ec80f51b97de5ea14877ec1de16b9c4a7e0361cd7a11e9ccd2f0063a88d3bb908a0434348a64d065ca2bf02f2f44083f78ab79299827caa58edc660a00320090e85666fc37ce99903c85a9604906f76f02620c34ad7fcad5d2a7389c6c7978968811301a5a7562de55e778bc90d0c43a1b77e6809d5a985df228b99f27af9a6297dcdfda380fb5fa92b18b35dfcfc0acfa71b2e9d58f6b02dca8ce54d81d5614e9c9120a6531a99090dd866877048a880fe32ee3d0712cd6e31b078e7b0034e332936832149c430154d09a34b6d68ea0e783fcd41a481bb587112249ae8001a7ffff947b1f41e7486150c73e6813be46f9d36b477a00232c065430837de2e47bc56f960206cdd2d9f391314f0924003581ef0b17db8a4aa280ea14f6f59475c073c1022144bd35e06017d25e38073de0597f5e277a9445020ffd9f68706a674278a03e528e521c266944431406b97ee53deebbb10608184f091634bc9c0dc073465664fb6dc4a8a6ba6814e884f089a99cad212bcd01b1124fcbbb2a5604d9920539e74f4a7578bb4ccf4b022c66f0256aba9702ea658156fb57c9289dd642fc0801838008e7fffc7fff9800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3814968261) (instOfNatNat (nat_lit 3814968261))) (@OfNat.ofNat Nat (nat_lit 3815248852) (instOfNatNat (nat_lit 3815248852))) (@OfNat.ofNat Nat (nat_lit 3944241714896432265380744535385788641772186620379711900502311442817350156984213164967752891952133705585675791733263614502688002374174335346492525272711834120846654654203726684355899177493584870831483963261784916358743501303671750854699704367069578396224805339323887893814401884604636132557582864715788774849101437149321151271317854392897884406341273342972339538393776804269774531600593028889818809869929594246487115727015768360901701519073182980269017052493327575130663785931896271404032820913754408433596534783631658574883337184771028598464435619885978926264260356237244188049550826016855680786420186296860458916455692392877274052547901318558498620616100492357415434028126489922579043477811379831896191779583569355574222055845930116946564598670464218108868952254012165815297312930949355675068006906992246814442925906359019870809852506100814071215910873771629900359152890128420691391078142420620486554171787652890440446906922186598467600683335891730956334517915608169462984435790247608442184240272947460731820069352550470338676959387948689403701962725760290044321579997928346850630084525520616798526951039028251568221297007474067886178824761309760851770594925101740143979770832200358110000299073530460737483279507141270087258590565204281655698837266873022134230393474823530342689356051491038365051065745180884086101511919955544142780342757735383334839947787900651996266774051043464298273496637463368945295784165753223013622512220949576930777437256349365095851741110195212030101219085984140485688259561418751127593064952758946900732958094242498278535830894215908214688520693294218706773805459479276073745713867154889387912135420918555753047159917508176355238797778197434690337919810907888451156943982338026825113480653864761947012879483003047291326839073849507159544159352944026984397977978809794351250892203171851399017380328009993293022941857561349670149275460312352172821462153320907063099866583163421895017381186212432019012448466833249838997878412539171942783117427547251264702494694623708269481643339456326978015186746363985542576724940679741022384917707373037944716890698725294756042322604449173366676420962160925911842415484558514368430084331188122651759593735805040551198216489261724380832325477769059918297880129775647314284888247401608751898260959803033085837186980053735063594043600154774045735988170049131736173923547113933943342917898074093647566580617717081170974464516504543699072285765431945697360952852259372945804312142293928253920382288457671493278436962291818619368824031344920036811560640496531273502671949062868588310919853902064559741786151208644700528429099934012068668713353912214894400781552044555207500769391477486047396850873054065985402251292984712714102761191507648326758954165911460182033207792959468936111391540198853326372691260827400072847854488478053786206303526083312687393990959610339925696967489561590992836639743574131542334137623016870367815282063386651403075281094130325437687939314222504999152816829729800463648530302663240814929536311675993737423137334350245769655565976892203096810323286650585635542004574737110854991976537018860613844818226809943502180731385375675704123798113211595932324273509456017472444133386730609805327582942907554187384309256227929607187094842463878478610037787819960631507719399084669246553636107303299135849871389849928629024218593949628151133332062563787738190606347200362119671440423936307866133542923422235672681736081137787883822077415824913746251189980960207288565186029227654845494633278805915957453687482701839198069175658998364056556748294852555413459210203006020561584721971128869831205590517370513524662216719199457922791343688310888516966030085596502059951873786676437823421862672589477583108944900309543807103608280910392995463672472626294553338148283344213576221430060190924167846430612678534452101398697905038040706487467157729004149942512929191061592397900767158463522187392104005632) (instOfNatNat (nat_lit 3944241714896432265380744535385788641772186620379711900502311442817350156984213164967752891952133705585675791733263614502688002374174335346492525272711834120846654654203726684355899177493584870831483963261784916358743501303671750854699704367069578396224805339323887893814401884604636132557582864715788774849101437149321151271317854392897884406341273342972339538393776804269774531600593028889818809869929594246487115727015768360901701519073182980269017052493327575130663785931896271404032820913754408433596534783631658574883337184771028598464435619885978926264260356237244188049550826016855680786420186296860458916455692392877274052547901318558498620616100492357415434028126489922579043477811379831896191779583569355574222055845930116946564598670464218108868952254012165815297312930949355675068006906992246814442925906359019870809852506100814071215910873771629900359152890128420691391078142420620486554171787652890440446906922186598467600683335891730956334517915608169462984435790247608442184240272947460731820069352550470338676959387948689403701962725760290044321579997928346850630084525520616798526951039028251568221297007474067886178824761309760851770594925101740143979770832200358110000299073530460737483279507141270087258590565204281655698837266873022134230393474823530342689356051491038365051065745180884086101511919955544142780342757735383334839947787900651996266774051043464298273496637463368945295784165753223013622512220949576930777437256349365095851741110195212030101219085984140485688259561418751127593064952758946900732958094242498278535830894215908214688520693294218706773805459479276073745713867154889387912135420918555753047159917508176355238797778197434690337919810907888451156943982338026825113480653864761947012879483003047291326839073849507159544159352944026984397977978809794351250892203171851399017380328009993293022941857561349670149275460312352172821462153320907063099866583163421895017381186212432019012448466833249838997878412539171942783117427547251264702494694623708269481643339456326978015186746363985542576724940679741022384917707373037944716890698725294756042322604449173366676420962160925911842415484558514368430084331188122651759593735805040551198216489261724380832325477769059918297880129775647314284888247401608751898260959803033085837186980053735063594043600154774045735988170049131736173923547113933943342917898074093647566580617717081170974464516504543699072285765431945697360952852259372945804312142293928253920382288457671493278436962291818619368824031344920036811560640496531273502671949062868588310919853902064559741786151208644700528429099934012068668713353912214894400781552044555207500769391477486047396850873054065985402251292984712714102761191507648326758954165911460182033207792959468936111391540198853326372691260827400072847854488478053786206303526083312687393990959610339925696967489561590992836639743574131542334137623016870367815282063386651403075281094130325437687939314222504999152816829729800463648530302663240814929536311675993737423137334350245769655565976892203096810323286650585635542004574737110854991976537018860613844818226809943502180731385375675704123798113211595932324273509456017472444133386730609805327582942907554187384309256227929607187094842463878478610037787819960631507719399084669246553636107303299135849871389849928629024218593949628151133332062563787738190606347200362119671440423936307866133542923422235672681736081137787883822077415824913746251189980960207288565186029227654845494633278805915957453687482701839198069175658998364056556748294852555413459210203006020561584721971128869831205590517370513524662216719199457922791343688310888516966030085596502059951873786676437823421862672589477583108944900309543807103608280910392995463672472626294553338148283344213576221430060190924167846430612678534452101398697905038040706487467157729004149942512929191061592397900767158463522187392104005632)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece157_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece157_q852_oai
