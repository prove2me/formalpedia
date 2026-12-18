-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece242_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:22.137372+00:00
-- url     : https://prove2.me/submissions/3c1a5f7b-f650-4cf1-907b-963f40c3d8df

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
private theorem piece242_q852_oai : Chunk 7567348720 7567378960 :=
  certify 0xb1a43c489be56ae82a193405de47754c33be54aa08091f10e5b7e972873745013da85119fced3223622580786326a43487e443d0224f336059a5ade45dbe581bc7cb100f592a170ad1c09b4daa1719c88759e80fdffee88fefa539fe91c0d324872d646cca43b228087a99c0ec2b54fa58e878d5c0a31adb464181fbe75f9b63b3e650e7e45135140325f69167b5f0f4b08606c2aeee1454e4dbd650134036c151066aa60e973ee8306c81b1eea3302fc7ab4fa3bee0e8664d3b9f38a380e7a456e4c291fdfa50c07a7cc6507e74f6f4c819601d35a52cb1dac7283f02f607083ee90b31a248a017724bffaadc51da917a0954098ebf9620ce0465d94cf3dc8d9ccbe293f02e9a250c9bfce43dd81ab3a6fe6b69274d5d0c026974e7205729ace2b65ea60397cf1478bd69194f3ff1225201bce0388f1e2803866e877ea0b6f21c10071a4aca34f611d2bde6e78006802108c69acd9a2800a4f12819ca1f80235c609429e48e33f5dc510360f0b6d277c8a1b771e100e463a3dceaec02a4d743be950559e0796680bcad9a7bee3a5b4e355c6f34490d65ca9f803d2121b58df7c73900daa07168f870489015a5801febb80c249ae8df676b8d09cbdffe64b9e0286e46538d360e3301c7003c04b38c6160405347f9faa011a8ad3a33116fb6e8e6ee9b62777b5846e265800953a8905c66bb27ed5fae59ce5a6441c8e070056620efbea13e3f000406fdd7e20fee5448a0187fcdab55a6632d8376a8c6cb609132fd892062f8ca0a1ed4ad25d9247ef20b0438a043567a938eabe5fcf4002f4a97e8b2a449ab2ac3a6079aba5a14756932d8e670bd5bb5f2c8749fe58069de52e441cacbca61d6cc3a7570637a03cf3e0b0482271ff3c250580385e3fe69e01428f17ed7804cdb2d1401f37cb71568f934e7e01949dc357d155738ab0d1d540bf66f0e1c280a65c9b2984bd75150bfb45140dcc3bcb797255902adeba4770eb78fdcd4b00711f4b8d584192453f69166a094100711f4b8d47deae1ade5f847cedc3490306b50341f1f27da21ce580554a6168e52ce856fc038e4bd2546ce688bdd25893ae80554a6168e52ce856fbf256c16b6f7a14b2c06f1e8819cafec48dde7b0e4e818fc61dce66e234fdcb3b20672bfb123779ec391fef9541b51a7b679b39600ff0aa73cc02b2f2955801b667f6c556f0e68194e831ff0aa8b4c9334d584e47b220f2380107d1faf2098d5f848136c5fe99d81abe6fef67a1387f32d423490940358e016ab461e624eaec385c874b3670fe65a8469212806b1c0299ad9fc19d44e0c78e49680057800028000280000800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7567348720) (instOfNatNat (nat_lit 7567348720))) (@OfNat.ofNat Nat (nat_lit 7567378960) (instOfNatNat (nat_lit 7567378960))) (@OfNat.ofNat Nat (nat_lit 13143511642232497648495292193829224369291988327651095040846737072524020172616505998353380038050055552845328739052147568219588455039014112488855132857288846992060777546430525515931332027947201912131352549967951499747651595045716765956560735912796180690745435554456735839851794434727266408592115149240234317771444937641446670486728956885276224222164001848405654631311465856771708997717378745785035434310026034452537422475003429153242626600559452445092025527545112901099891523699252971578326128030170167605102935603496029121373366912593259061576862151871970721095616514041607048168153216858549876308982645142418305069157644067611021996104668486477533369251325699083033989330934909220000960291830667776963381853841471299585303857524305277089284392403146809134560329615146393717791011946540733778797990744842913450884561079429018219964597626747594485657576678272963843087180702379947698353167952872087339602449950937265905116399446742421449374351564199227358066540850203969329077754491668566071515028240711059807576368114345278318512959638815287159136203322182656163176572429758569528371997424533640053831739183992399098526467477900716112970392337007659550567374040519618046583617598846714744573246955676249392365661714787956249785497883799765876836557915285147477731369067526218243209301289111474883483640828818998820474708728522821262418572360864225974533099079638083229562081258505385023290981504593737323235619389749921636319452950794865144723081241416520365610347574941142554978982481175527160139500785179041980214261367485558638204400849408125306150272015262599022179286260438290870987416961694050210464729635166060428147047745370258404147234122647512814776342488287611744763637637328325036455012234988402594022147375459418636025321020189785770466993954734835486196710494618964669380756337419798940863290161777656826776586370282629990775680953254786826630286025616018017338634958585030377945141855126830551590139228900928537505178711620023922924263479670999443573581398177951868501891468915924833053888288256763224150533133432746508216608798352217246013854237901876567310818737455439405777460471899803521929870607635436611135092378896972608277366131797092555579691252149470577379082138626614102324802487778422836863192358695165823298146694784078991017061096225351496180285037594959420513184983620780033) (instOfNatNat (nat_lit 13143511642232497648495292193829224369291988327651095040846737072524020172616505998353380038050055552845328739052147568219588455039014112488855132857288846992060777546430525515931332027947201912131352549967951499747651595045716765956560735912796180690745435554456735839851794434727266408592115149240234317771444937641446670486728956885276224222164001848405654631311465856771708997717378745785035434310026034452537422475003429153242626600559452445092025527545112901099891523699252971578326128030170167605102935603496029121373366912593259061576862151871970721095616514041607048168153216858549876308982645142418305069157644067611021996104668486477533369251325699083033989330934909220000960291830667776963381853841471299585303857524305277089284392403146809134560329615146393717791011946540733778797990744842913450884561079429018219964597626747594485657576678272963843087180702379947698353167952872087339602449950937265905116399446742421449374351564199227358066540850203969329077754491668566071515028240711059807576368114345278318512959638815287159136203322182656163176572429758569528371997424533640053831739183992399098526467477900716112970392337007659550567374040519618046583617598846714744573246955676249392365661714787956249785497883799765876836557915285147477731369067526218243209301289111474883483640828818998820474708728522821262418572360864225974533099079638083229562081258505385023290981504593737323235619389749921636319452950794865144723081241416520365610347574941142554978982481175527160139500785179041980214261367485558638204400849408125306150272015262599022179286260438290870987416961694050210464729635166060428147047745370258404147234122647512814776342488287611744763637637328325036455012234988402594022147375459418636025321020189785770466993954734835486196710494618964669380756337419798940863290161777656826776586370282629990775680953254786826630286025616018017338634958585030377945141855126830551590139228900928537505178711620023922924263479670999443573581398177951868501891468915924833053888288256763224150533133432746508216608798352217246013854237901876567310818737455439405777460471899803521929870607635436611135092378896972608277366131797092555579691252149470577379082138626614102324802487778422836863192358695165823298146694784078991017061096225351496180285037594959420513184983620780033)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece242_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece242_q852_oai
