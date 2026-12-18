-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece272_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:34.588008+00:00
-- url     : https://prove2.me/submissions/27606718-8547-44fb-858a-461bc118d241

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
private theorem piece272_q852_oai : Chunk 7699590932 7700723824 :=
  certify 0x1971ddbdf7703739712de681a29208343e3ec8bbe852c0180832d9ff9737199224805a0e24c678bb1bf12872c0a3075c20325a69081019605a448a0e5c84314977140c4ca0d9b7de9c62303e960645db8db78bd4ce2d9324087684c50275f553c3a1a680e14992a0bc4e34ec5492c0975952385b5b75fd82ba681059e641dbdddec1510c9020351a3c01ccbe40fd82580751b5b55e870f23780d2c07b9af99dc21c50572df9603c99894805a3edd5354cb00964374a5e8197b0fe5e580cc5e6ba9baa8ebb2e7c90256117c23fd41c2e3f06581d049ea07359221007ab2c0b37dac5656a7bacef969606300d0acf5a44a2f11f240e9c2e16cb218f730b28e07548f141a360c981ac4cb022efb9fd84616048a8039a01d1bb124a29f6628a1f240713aa8fd08877a55e81bf7e212d1e29d8b05432c08134d7e045a2f688cb3e680c59069b69297643be66cd02eb062bad0eaf45ffaf658140ea591faa892a191a1cd036a72a9b53b275c03339204bf1949837a7d0e9ff4d340d5d59c79cbaf3ceebb396024cd4478333238d86164b017b77354e4d4ba8afc869a032b8613c17a42c2343853406340921aef0d29e45759607ddc6884bb0758380532408ed0be5e8574e91d0c266817504d1f7a0ac3a37dc50171a369b985ad14dfed79a013e67a8c75a6145ca60cb03a2040caf270cd4d18be581d7c61538c3ff7c99e31c0800267ffdf800f080019cca9669a0b4f7cb7acd96061f9776409adfaa4723240b6b4e2f3554b08b2e081afbd4f5b7484d58b4d72c0adc3e692e80d10bbf38e05e2365061ddbbc4bd2fcb0298adc960756057ffd679a07c97aa0beae0c9cfa03240f0435c4ee60160bec38e04b8dcba85d1a6696c27cb01c0cb6cf457537d47dd9205e41ea34ad04c504113cb0335d86f2a5fc2dd2501920638a6e51a0bd61eaf40125f2d0f6b3b18ef678e04ce73cb0cd644e0830bcb0358b1c84b5eb480370d9205f530ef2177c6b65ecc702575d2896a8fb4dc9863805207e8b78eeb00c05c502ec154a91b9d480c9ee381b4357012d68337eef71c0af589026aca442ef7e022453676ea0965ad97140b999339b0b9767b7604474439028fdbc0ed31401c7713a585c5b070f86064c2ec472862e0abdb140b73591e77126576be081ec301422e65958b8c103ed81ff1c6162ee838204a4964d374cbc41dbf032d5845defee885b8185d035072f63304170c0e2970a353a7aabdc80757f34b543248e6afc0d8ad7059719d45a8131c66a163acc74ee269cd038967a7d9fb50c45df81995df838f788bc41a072c02a080898d9a561f76068c22f8ae61d05baf4094f5de9e9b67ee877e053b20f054f1d3f90bf005325881b789578155bfc98168861c0169c902dee7c96caebe16a058932eb2c9a03cd2f40a9a08bfabaaa58b7605d6791454376a498bf028cbb3426ab0eb5560d65814154e2570b1b52dc0dc394a79f621dd243de480a6ab87b4b2fec66ec0c9b2d3ef7a28e0a0e08166141c12f8da0c5ec1024b566f9a2edf146df800e5c34ab4ac694abd00c10b79cb7ccaa4f5f812ffdb84d78fca716fc0479fa0ad341ec2cde804a732b65226e6cc0ac440fc2d88e5cec3e281243242ada070e67c3c501fbfb8dc5a1e428d982044b06e62ebf63bc22f140e0605e578216b609204c3040800f7800877ffe77ffe380002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7699590932) (instOfNatNat (nat_lit 7699590932))) (@OfNat.ofNat Nat (nat_lit 7700723824) (instOfNatNat (nat_lit 7700723824))) (@OfNat.ofNat Nat (nat_lit 249205032052626953724478940206828706346537874591199985341572691397506888860638482022212733757424321170294262281529746213064505521962869955633779980813996312157069130793371168145880882120678223462857908794826025396432045270519644089684859121683506740120000389375597861709112447452456906297013268382378059088594805452824364656998989314439928308400683146388241372032823392760798147817227803228804470700774499980213707505844217574576667559683676823597518793239323812911583458108866677228244722251452858412055915195377541277726669530554084659277804748786542251872103974369239715800002014752030008099312786299593591731006700978185211426651719223894574236513943770892628901114134795974792827293985178950061062324673990722843016621284070136732193064000169628663666793609008341740880603776853699288719031291998333614580639503831471354899004428178542351979830742372475406104479529602558451293978657318961524108152220675636320888299978617277619756710841071367375301571479529405305300164221046840794103471309053379890903758613631111953938631983975626834192298880667422052724203758576743026856528113232520079552433821940428275044598525718291892541717402154459918600801389312791270847488831920484837114687223479705921927433505203084436169095640571692861392747646947975538262906623405609822224004848649373370223624177115389035284145292295262939723740056147424815737942473640187024689239661485539462200574569933355531022445717147751293731680702517323097789272105082020153412827036601482627361208052036294558536082997224111693586587785803839348508676426346409397491387703674715101975204804000225918555939994644695667926286218634050647076462437845375112950316233451518774021556052605154809785053690222924696024313033665374537023530821992716699995946342854277770318219857729666548224603872364019686751243507607616170756719899772614715882418552088969558304990911426110485144776915749719410784413552431716817895655052217550567108024141377155122307400803491694495568727099717479741193150904760537869238758515643521428186026167563244929686096126543937220389941763896418314873060788088373290949781502877884083748827155588270061559208225675255425889048588991704143165849837878061420027738650197428024916201945572639540030506058820284369914601045142955016471935794768743909903084779129567765814179122202574220939566360562451861467076066291888469451999372932291241829805920888809147813864355266515643113234243376521439686989822645939967256784549800246170538831266205691563610229272946161274021048789631986497922837859348464381810029034057235581845933452598658408299959791612607464070290332023515366978279430809276046558722559642156745598975937042431291203094545217353992489026240855874811031701610190563644517027523703514138697299926524892324011277352394771694472435520095120416218368930632594045557169757946758859857932497316348854204470474817084796060621445786727259636727502363815183599037517638125169151578059519128023245459849090714046263984129) (instOfNatNat (nat_lit 249205032052626953724478940206828706346537874591199985341572691397506888860638482022212733757424321170294262281529746213064505521962869955633779980813996312157069130793371168145880882120678223462857908794826025396432045270519644089684859121683506740120000389375597861709112447452456906297013268382378059088594805452824364656998989314439928308400683146388241372032823392760798147817227803228804470700774499980213707505844217574576667559683676823597518793239323812911583458108866677228244722251452858412055915195377541277726669530554084659277804748786542251872103974369239715800002014752030008099312786299593591731006700978185211426651719223894574236513943770892628901114134795974792827293985178950061062324673990722843016621284070136732193064000169628663666793609008341740880603776853699288719031291998333614580639503831471354899004428178542351979830742372475406104479529602558451293978657318961524108152220675636320888299978617277619756710841071367375301571479529405305300164221046840794103471309053379890903758613631111953938631983975626834192298880667422052724203758576743026856528113232520079552433821940428275044598525718291892541717402154459918600801389312791270847488831920484837114687223479705921927433505203084436169095640571692861392747646947975538262906623405609822224004848649373370223624177115389035284145292295262939723740056147424815737942473640187024689239661485539462200574569933355531022445717147751293731680702517323097789272105082020153412827036601482627361208052036294558536082997224111693586587785803839348508676426346409397491387703674715101975204804000225918555939994644695667926286218634050647076462437845375112950316233451518774021556052605154809785053690222924696024313033665374537023530821992716699995946342854277770318219857729666548224603872364019686751243507607616170756719899772614715882418552088969558304990911426110485144776915749719410784413552431716817895655052217550567108024141377155122307400803491694495568727099717479741193150904760537869238758515643521428186026167563244929686096126543937220389941763896418314873060788088373290949781502877884083748827155588270061559208225675255425889048588991704143165849837878061420027738650197428024916201945572639540030506058820284369914601045142955016471935794768743909903084779129567765814179122202574220939566360562451861467076066291888469451999372932291241829805920888809147813864355266515643113234243376521439686989822645939967256784549800246170538831266205691563610229272946161274021048789631986497922837859348464381810029034057235581845933452598658408299959791612607464070290332023515366978279430809276046558722559642156745598975937042431291203094545217353992489026240855874811031701610190563644517027523703514138697299926524892324011277352394771694472435520095120416218368930632594045557169757946758859857932497316348854204470474817084796060621445786727259636727502363815183599037517638125169151578059519128023245459849090714046263984129)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece272_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece272_q852_oai
