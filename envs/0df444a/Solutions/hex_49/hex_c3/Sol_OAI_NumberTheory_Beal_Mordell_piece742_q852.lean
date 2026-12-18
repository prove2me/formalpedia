-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece742_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:51:11.726613+00:00
-- url     : https://prove2.me/submissions/4bdc4e58-2af5-4c8d-a715-7f7ccc15da97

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
private theorem piece742_q852_oai : Chunk 46569227464 46608841972 :=
  certify 0x30005f00048a5db1669391454ebf71c0d46e0caa041111ec396481408a8690cf59eb5610c01b2f1ee82e826fe92019600660331bb2ad44d7fcf240412ae990e5155fe8e86480696ce3292b9ee1db491c01d341df999f56d04e0e4809b25a842e285f2cbdc50060d96f6079b7747698a020ced8740c7022b86b1402d336f2ed92a944dd628184d5d899b782a49f10c028571798c51766d0ee280743a1053c2d5f13dc100ef4c1ca1542d5af806381a60fde29350e7c2470c08003b800218003b8001f26eae78720cb8e0ac2de6802de028fc99653335bc500d5ac4da161e9a61b98a03b8bf3f327eadb3923c701820eae2bd450bc5b4f9206285b14e9109725243c70051043f7b0391f296218052ca78dfa9c07513671c01359d31564af1be17e0684cc36be336788f7f1403a77a30020f378cf9228052c460a940c43e7bc100899799b3c00e321d81f582512a49e3eb3bd00d350ee911d0fb55e618100075000390007100034392b929a9c1e6aa5a352c064b37f63bf4408c32ec9605883b0a933090b51a254b0101b48403c074e9fe82012bbee4fc41533afaac70045c2d00508c1e4e90e381eaa5470738a983b641010128d55ca25e9870d63802453162ac9f1d81cfc054f41ea7ed3569511860144e61ea925d0ba23f0394701b216de6b7edf802d56f9b59c7f9adefc0f3afc9719aba11793da4810006f0002f0006b0002a7d88088bc48f1d15b5b2c08d6aab969c24c7d9ab648070f5277ce3e0a4ca131c045151fd3d95ba09c438e00ae1f905736eb79ffdb2409ef96116f048be43e860120b0243a04a5326e1c7025bf13b7a84172e1d807484a7de474caa6b371c0392e0cea19fcf03e98601ab01cee77f8245825140a4796c4e92777b797e045d2157c65a98826bf00298cc55a2cb80e75de39a01286518d24ba71f86e0cb00b45a7a5d200e3615f806fd52061115a66e7c1f2c035b60324e0c6f0f6eb396028c669699e490aabb0089d03085f657494982014130e89df7c7837031d300cfc790cc6a040019c00094001840008443711922efa1d203ff2403586812606976ca737f96016ca235b11bc92b0f4066a3f2c3e6013ef85b6480f97713c9572c33a83b1c0316d203accd9534b58e48181a8649f4b89959f64500f441d4698e79c8bc56380716c7f5d068c8c33d007eb8ad0893501ebce8a02f22ad2f781553b6f514039e1295ede0f4b62f8605a24617adb8e63e2ec30082c3fcd9930d16c7a019a4c3d09759af5ab41334028c4e5dc907086a2a659604daef4129c0c0266f403daef7bbcefeba8708601b1594e9624e2ca2f40384a072ad90f997bab8e00c8afc6042b37a1bb001a9d450497ecdbfb1b8bcab806850f678d1da5c2ebe8002e8000d8002c8000b6d45edd71c73fd75e0e481d51961b5c224ee5b971c099f1dd1c3940af5fc08e051057cb4d666fad4765240295fff74328584a4198e02471aa220e1ee0175d3240800298001f80015800088000b800098000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 46569227464) (instOfNatNat (nat_lit 46569227464))) (@OfNat.ofNat Nat (nat_lit 46608841972) (instOfNatNat (nat_lit 46608841972))) (@OfNat.ofNat Nat (nat_lit 580680121354682720496362774281209617843368890743570709729938199202266288766846337295397049169826280931483104103285804019222545862745093895272248248742105126965896796100112800820113024984612008076408424032737322011660718772023544823496818112471375320725705414967276056285288734847338308096932136948512941287409186000618335218726369327914440791830056113740484798474480413985338240457164455704326955598735940567850243844705266808548644625566262525362113901907166703724149659294620993748428500011507683328874839060910728152009736549527481869089847134875991461982540395294029839807005573074162844060686192084965613023249923820668203414631627424924627191268349773927970568421511432264374725521752253458285969959701200637208457983459078006891949717457951359197647927109824365430635947782197117381925297539078487877079999018421148188862927336519595875968064028823535104462459931872725493466381718319603702598562760934212803165540958276134495649516779966560965033176881350614396647665730641030838033038357733259251621803672006068271118506228921966664576005352302388645264082320290472645135069148129831551737014539846552446105633758218591514436982460523909462012891549177507043264319271314331873805410935173422282791995966128148336360559724053471421787498492946475819799721270475929187584711687052113671836569305891187387460717846584919437892787702135141807936055091653180215891627771523481297207317249522442632163117046407953520242410267690689631179955131290032140111298757001629654265799144169918633169791433243116316488372335352831382737793944008208774011420953878910376008652163070782445974901743972295716776389877371254331067702516449016994567134051223494653982737779080646291468219445529593692128170123947751114226665654835599457557987235271446716540977599948575430593849031019815800786930651874328922155949623218638581637428878610771145912724176544660310606177658184181168035999325837372884238015192654667559560886305223870235219860620452317983776601226895367435330951876833026541851042205049470111387319542472733490415766651835650828834525436091312875163955075389988008675965695523607211009745755938736853882026647828026309331524784346420387483710075733230489422802590532473924389584308386597783614935164463573612999707287043108189932530482491731017231768345344832642671414624387693204918962335899203052076653895376116459109536686450783627614412044398322944841259171475194189149709975956949366162727470418775526096276273819780169341990869317657447561694568311755294575124034543259113062959167060825234542665555134704526865258685374681609995223189942345157926131875899866851526276153247933663345639435) (instOfNatNat (nat_lit 580680121354682720496362774281209617843368890743570709729938199202266288766846337295397049169826280931483104103285804019222545862745093895272248248742105126965896796100112800820113024984612008076408424032737322011660718772023544823496818112471375320725705414967276056285288734847338308096932136948512941287409186000618335218726369327914440791830056113740484798474480413985338240457164455704326955598735940567850243844705266808548644625566262525362113901907166703724149659294620993748428500011507683328874839060910728152009736549527481869089847134875991461982540395294029839807005573074162844060686192084965613023249923820668203414631627424924627191268349773927970568421511432264374725521752253458285969959701200637208457983459078006891949717457951359197647927109824365430635947782197117381925297539078487877079999018421148188862927336519595875968064028823535104462459931872725493466381718319603702598562760934212803165540958276134495649516779966560965033176881350614396647665730641030838033038357733259251621803672006068271118506228921966664576005352302388645264082320290472645135069148129831551737014539846552446105633758218591514436982460523909462012891549177507043264319271314331873805410935173422282791995966128148336360559724053471421787498492946475819799721270475929187584711687052113671836569305891187387460717846584919437892787702135141807936055091653180215891627771523481297207317249522442632163117046407953520242410267690689631179955131290032140111298757001629654265799144169918633169791433243116316488372335352831382737793944008208774011420953878910376008652163070782445974901743972295716776389877371254331067702516449016994567134051223494653982737779080646291468219445529593692128170123947751114226665654835599457557987235271446716540977599948575430593849031019815800786930651874328922155949623218638581637428878610771145912724176544660310606177658184181168035999325837372884238015192654667559560886305223870235219860620452317983776601226895367435330951876833026541851042205049470111387319542472733490415766651835650828834525436091312875163955075389988008675965695523607211009745755938736853882026647828026309331524784346420387483710075733230489422802590532473924389584308386597783614935164463573612999707287043108189932530482491731017231768345344832642671414624387693204918962335899203052076653895376116459109536686450783627614412044398322944841259171475194189149709975956949366162727470418775526096276273819780169341990869317657447561694568311755294575124034543259113062959167060825234542665555134704526865258685374681609995223189942345157926131875899866851526276153247933663345639435)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece742_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece742_q852_oai
