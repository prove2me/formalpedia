-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece217_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:27.332484+00:00
-- url     : https://prove2.me/submissions/d745813a-f776-48b9-a031-1aaedd95c58f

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
private theorem piece217_q852_oai : Chunk 7553505928 7554130284 :=
  certify 0xe4b17ccebbacb052ace4b022b4898bfb6f2dc72054c8ec45f0947068bf0227252d4e91da48f7a04c83ab0d1b3ba937029648130add7e833de069a034b8a9efc281227cbf0211b46a933efa72523619a031fbd4796bf72c40c2be2c8534c075fe7e059cf3e25fa8fb3b0f40afcc097a2bfbecb3b86072f6bc296b5cc151bf03db4e50e796cc2571f8043ba12a81017fe55c103400cc62be3d7a9758204c4c6dd965e7ba0d50409851fa0bf152fd91f22803183d2dbe63874c0fc0cc2afa63dbee2e7f886053f0d46832d2c25cd43028bec8dd2d0b7991a6180080f4828792ec20dc1009c42c9b35bc7fa0ea18074dad54d94d3bf2610c0fbf7df24c39e4fa3f86018a96f75e87d9d8364302c9a3070d96f0f427a011d3008ba31d85d0e4302e8085ff34ac443738206d721646283441a7e43039b6ee2344ee9386278a037fa77284a169ca33b140d12897c12e444aff02281257e3e0e31776027a51c00310a3b0194e3ad1b8603c5486e8bc098e5303140db5b940f7bc97d95e86049e88b5ca495e0478bc703cbfb05bb0fa0181ab8a058325209748f6ddaa4303ce74aab74d755cb4a180db80f998b3739ef6e51c08ca70a6d7ec234285a2801f160aa2f6171ea090c07b6684d2dc99fdc0c6280a71a0d9ab29c8163991c0f7b1be9562b149e5a228113c330433e48c7dd351c032615725e14ddc07de2817a7c82de751c158e74500ade8e3b187c0ba3408a06c8ed3681b091ff6e514077e0327d59e65724288e0435dfed17b9a2d4dd4302c89ee067b33a9dd41e3819b78704946112d7f971c07a532d45f1e26c507a2819dda8dba5538a792645032ecbfe7f79acd60df80b209b9e17f8460ad511c0af35f8f1d8c153bed08e062a7c8db35a8f8844bc702279a80c210fa9400079203ba12c7cfc0b471af514087c31b93fe30ed23088e032e0056d8b75e5f6f403918b125dc0efc3120815bd22e83c8a0da0341012bd8122f2a2f303736381000ecfffff6bd52ffdd2dc56266fdcd029c3b7b1ccd9d75169569a04613b77ad38cb5916ced340990499f42376f1a9c1c2681309fea42dca3573253f2c0a9c0e1b1d27c7d5c20815724ab582c21f5ac7c72c0be93ed539e73105dec2481554f574dfc2b683ea592c0a94600f4de00ce296c4960579a1c199317d58e7bb2408cabba0b5b8f9f58ac8e0495466c37ed25690cdd240a2b7941bd2cbbd9296280ec57a7a4ce716dced0c09fc525c2bc4fd4ac8a64815d92ec5a3c796bce051c096cee415b8dfe27f008e057664b7999c995f6ff140098f9c7688c7384a6081d7b7b2b5394695204103f4f2935b9e12d981049d7707c53964ccd0c0c32b6416ab00d1b8cab2681fd1ea677dc48f2c4fc0a8d79f2dd7f12e168e396011561522c40e27ae40a1829197a2483bfe89d96011ad651b27fef13703255ee7be59d3667206a0749ec43a2034e408358d5f453bc742ef62807536891974f873eacbf2c07e92f83dfe3a5d7260811b4b3d8d636a0f7b0c502d46da48ab47888f5f81a758f499f2ba8c5a3e4cd03306a9f5e682bd981a0a55c1969d90f88d4502b76be82f0e4593e98204eb93bf9df5affd4294702a328f566726f1185f81469e29f50fb0c64afc09455f9d6ca0eb87488b9605174d97960a41442b04097e53c16da4dbc61a45960614bdaa6378d79b1bf03275be17c3635ec3df81e95b55bc75529d102bc900d182f39f5a6fd321f80cb281a9bc4ac21ccc102aee1869bfffd124c61818929d69d052e15ac70c0d43dd7a67c607c7828606a552ea82daded5ef40800f2800667ffec7ffe9800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7553505928) (instOfNatNat (nat_lit 7553505928))) (@OfNat.ofNat Nat (nat_lit 7554130284) (instOfNatNat (nat_lit 7554130284))) (@OfNat.ofNat Nat (nat_lit 736356940021550831170482789017663715227081782978845047975043437153824116731566871559065454189821524288526854198684762653067653387122601673848522079303869102757074504981474791369588653750348189998393756379154478160332745167211398447824407115728806251127813110306300275966952417852631169222662493658784657622307822364275008548964312918155481554706082668411315110561999025284716751176295828072487411100104638393070800031091454036212053066687138686714463911332637236245767971867837570017351762126948693080494581790111598605837102630498430435226299228282560879721730286445696236817951759200349402131337249452830791962095186677237159763070987841612311917117482964668912992695170267470391088760090943293673465568744520411254467728193696448618752508160286771590368447223792521521139711589885912706217517841587398426965910342054163514922893717665151352209466507961753263308437337381116625228206767525010372117239835072609953446902090327763189824160861495849362175420668392549709214648376471373997044448969291833677345260457085815802355491572546874905886939019674367166015037132529919987442435898200075429892131472740520982365670453664080562291781551740142179356445874841881969281064529923092456562102954346520974467469784290166006191769243317620965506939724457840677299412919564268195086363599905185286688201398840461787196584710256077765602700276459242256494871744088608992245292508695164838834252720637007560282756297346969683782672556296899569878774349526968175474354623810631901366170794376896362937803422417832330283002784726039453045884516961208450964610743832049332096010624300449190410834248355748379999238668052608518459137813581448896617379417747011289974131677705854294542358452354569703918652626684454571408303623496853416712838688117305100077171869883346119647996143420836661490357591317039521066461173901878149150878370109696055531893644380189876229032849820972841795292147003828541403314841162590440662827634602187804524005357601747304494822351031243023999786952162599320352633476596541243099699536264193585110426010834103163590340275091449703156678957106599925820245654715493066803177225377970781021550260260854004866991148124545584995457864422603136701670821376762124009416735220819304137680199553660885774001004965445986756979987818875113075436050990002512238845803476953861507356889680478555708192076715460178162429822299754322814185573618953325726938456510030988758804601913538840723997387575636622467634835594021485200268995842985586675896289968796207861184486567508420453251411116154286757545810411999024578001746827511134034576244544896419788898654823433622395731398324002000730594263956359582850577832631035609114211847307693511519562005332049337938673671120536289217354584473827462540875598322158086875621319361967194020008831127171562714911941739132071995552735194407417876809374148680353917756589430929520202645127724988991047463673166566584260422721680850908759320073812301878708283219941755634162896106646261400838078035733957879705622352643194886701360377535493724512909032084505887480613565551354253018963512705537435725027781016104351169601258718558717840985937602058410340296204461940815754464071668517568513) (instOfNatNat (nat_lit 736356940021550831170482789017663715227081782978845047975043437153824116731566871559065454189821524288526854198684762653067653387122601673848522079303869102757074504981474791369588653750348189998393756379154478160332745167211398447824407115728806251127813110306300275966952417852631169222662493658784657622307822364275008548964312918155481554706082668411315110561999025284716751176295828072487411100104638393070800031091454036212053066687138686714463911332637236245767971867837570017351762126948693080494581790111598605837102630498430435226299228282560879721730286445696236817951759200349402131337249452830791962095186677237159763070987841612311917117482964668912992695170267470391088760090943293673465568744520411254467728193696448618752508160286771590368447223792521521139711589885912706217517841587398426965910342054163514922893717665151352209466507961753263308437337381116625228206767525010372117239835072609953446902090327763189824160861495849362175420668392549709214648376471373997044448969291833677345260457085815802355491572546874905886939019674367166015037132529919987442435898200075429892131472740520982365670453664080562291781551740142179356445874841881969281064529923092456562102954346520974467469784290166006191769243317620965506939724457840677299412919564268195086363599905185286688201398840461787196584710256077765602700276459242256494871744088608992245292508695164838834252720637007560282756297346969683782672556296899569878774349526968175474354623810631901366170794376896362937803422417832330283002784726039453045884516961208450964610743832049332096010624300449190410834248355748379999238668052608518459137813581448896617379417747011289974131677705854294542358452354569703918652626684454571408303623496853416712838688117305100077171869883346119647996143420836661490357591317039521066461173901878149150878370109696055531893644380189876229032849820972841795292147003828541403314841162590440662827634602187804524005357601747304494822351031243023999786952162599320352633476596541243099699536264193585110426010834103163590340275091449703156678957106599925820245654715493066803177225377970781021550260260854004866991148124545584995457864422603136701670821376762124009416735220819304137680199553660885774001004965445986756979987818875113075436050990002512238845803476953861507356889680478555708192076715460178162429822299754322814185573618953325726938456510030988758804601913538840723997387575636622467634835594021485200268995842985586675896289968796207861184486567508420453251411116154286757545810411999024578001746827511134034576244544896419788898654823433622395731398324002000730594263956359582850577832631035609114211847307693511519562005332049337938673671120536289217354584473827462540875598322158086875621319361967194020008831127171562714911941739132071995552735194407417876809374148680353917756589430929520202645127724988991047463673166566584260422721680850908759320073812301878708283219941755634162896106646261400838078035733957879705622352643194886701360377535493724512909032084505887480613565551354253018963512705537435725027781016104351169601258718558717840985937602058410340296204461940815754464071668517568513)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece217_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece217_q852_oai
