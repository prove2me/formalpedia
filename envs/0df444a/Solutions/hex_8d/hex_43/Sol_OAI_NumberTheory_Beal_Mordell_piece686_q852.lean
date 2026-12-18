-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece686_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:56.086263+00:00
-- url     : https://prove2.me/submissions/a56e1386-9182-4853-b447-e8e9d484980e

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
private theorem piece686_q852_oai : Chunk 38756553568 38774573840 :=
  certify 0x1c072aba5f333abec68601ebb0d0f8a829c5f3f00328b6148c346231582012f89059c01456b70057fcbcef9d64c64d0cc9a0070b65677010bf37643024d2f7e6d993178100037000174001375d5f9104bb7752c0abd12d7070ee7183922801b0e8d006cfa2bd274500d83b61ec59d3e34b2a381ee31ce9b53816a8bd00ebdae0bc20da3e798205b95fe04c7246766eb44b0007b4a5b9a24ac95fe8a01ca6699ea8925e4b3f00d04220394da22eaee6380409c4aa3a69674a8dc500ff1afa5bd82f1bcbb23803564396e2d3eec8ac100017d2fa2ac71c72e5e8a1eb807ec8e7240b88ccdbb80030800085b4dd6265ebee6963a29602cb0d701a3092c51757240cfdb2001bd82dc4a7e010e8e3382823c952a43008860e38a8b4ecae8820588d77dcf5283f19f4303bd7658427b4c405d805031c45141c7199e58c900b3efc23abc5a725d806b736d71f896f97650c02d89c46bfe8281eda424805e3c335676e57bb0fc049ebd5ca696b2b7f698e0349611be6064bb4110403935e381957770afaea48bae07eb3377734b4132f2000ba0001943c48af14e44058a04658062e9111f1d3ae759b4c9019cda10fda30932618e3819ca07c176c19e702fc03ecc24f9f3921530cd64808bd5552f7b33b60ec0df403f028123404a098e06ae6c10f1c4bc3b2f40222c6754cbd0fe483bb62880786306f62f96bb88002b800040e42d803e9b3d46e622811bdc80487fa67c680d4900e16586a223bdc44858a01ff1a9c56c9375a7876cb01f8b4dc01787059753e3805ddbc64ef59725eae71c061d69df3e68875106860158358dad2997a7fb11400352ec85429f99e6c86017dacb736a1326e914300ba17857ad3c7b087a05292c7bd7cba1e8aa54700d163d14e691dc1f9f80531752f76b5bb6fb8212c0c6659a20c08d58818ccb3441811ab101c0ce21eaebb20a0daa381fa9b70d99d44414ec035c6b8fd84c3883bd18e017ece7a195c02c40c719bc64cf1850e848601f4b153342d98d6a02d4b031a9d4b149f49ee9d81970d2b1dcbdb9472b71c00fda6a6386842db97e040014c0000f7a87e358c6dbb0f19b240c200e766210953c49a6481ba340873abd9796afc074ae00631b7187284859600b99d1d2f4b89866f403d7ee704107287d8605960615d7843e83236d6ee1b3403494d4f242ce9dc9be281c424a8b6d2cfeab8dc500d8e089ccfecf8289f810004cfffffa62719929d893b5bd01bb474cbdd03c3bd7c8a0567ecd2556a7c6e2b9124025651271fec150b22a280e5e75ed7b97fa5eec02f5d2372700e1e29e819676e79b8440fd4330c0fc66c14dbbbc5bacffa4801d49ba795ce4c93902eee1d3d0e1e79bac48a0155bcfb44441406e409f003738763896eb886026adea0de79e4c37028c806466fd9ff545b8a01a66c9718b06a4fef402d9f10b01ad5ce15787968819dffd311fa07acb980024800048000a8000280009800078000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 38756553568) (instOfNatNat (nat_lit 38756553568))) (@OfNat.ofNat Nat (nat_lit 38774573840) (instOfNatNat (nat_lit 38774573840))) (@OfNat.ofNat Nat (nat_lit 59390271121519468840912111453003879762041369015910718536593223478859029341222031711344970265992973638001750664844699327968733042797174318156481413992709360602837731114154329459823102236498925952460639842947228670608837872136002474545962606607013438471863376112640296742952766697803928285681010805952178958738800919671129135453298938280355511238461516894776652186184261839892668399862696610772923714626086285942336655605358566578925590150035918960658325446339111603389978567935787027954676645120263612982461571527665924490438343585321538754004366023721271678895279781641975444845352880111664776993938976903452780410372493564531928022081220737595698714918996037790702746195090497898845409324746306103513125685445114426356212572689908082037848864977143899907867235589098285114258347124649161329406879992586639896297840749370502037375444879559409971081751294849132647239450012111386207201875712049228333727734013175772072093582900509562533904134254869167434902408048496494091911652966587111343802217267404195212702781326801391674795193904645255290741211905604610167259364227308808377225717377503651194529889605472828218230567916242541831198860179579842015793963020629695064676380025176479159664786257941501949466787555119718782738887766136905535510426656312093789160856451376687825137105181855139280440735504544211812599491062275903973076570167449303701913182895641216598114778699315824667723395034846406945487464901040914483876908703286580645083687373027026049577335472965099271953642543499363955719589477090957339908947047232207216666920146294675220870535548109834798549131183429850992797010174977651623571065763767804975539400187031825896776399877363088430814817559648263307333399483979582830132047064686040394989665818802722189533493203101686917197634787570196561304281040196644909352775570745036557352666952979279783178686086015045152770659011603123474536273869786074113943540711704911025921304682484744072918861424667111515930250952859857004068505189938508075326849776374095192431818915689385456962877591326035126012640693371853407226571392769068935700657440079231570595184857731215967852654850323255761333903837380762529445099513199656287946561840379813878278041133131458880904404521311199249611870860819220284057813506560479409887389755171976596392170142349907919723397564965820117994731538430000174136336751023448468757222878264732270484118473420651200409923768663174262472355631383098432081052978430218417665002957448401178099348752445674141990101424094217275368802144137861908664515762946700231710715583140860171564323908710223114150227696156681) (instOfNatNat (nat_lit 59390271121519468840912111453003879762041369015910718536593223478859029341222031711344970265992973638001750664844699327968733042797174318156481413992709360602837731114154329459823102236498925952460639842947228670608837872136002474545962606607013438471863376112640296742952766697803928285681010805952178958738800919671129135453298938280355511238461516894776652186184261839892668399862696610772923714626086285942336655605358566578925590150035918960658325446339111603389978567935787027954676645120263612982461571527665924490438343585321538754004366023721271678895279781641975444845352880111664776993938976903452780410372493564531928022081220737595698714918996037790702746195090497898845409324746306103513125685445114426356212572689908082037848864977143899907867235589098285114258347124649161329406879992586639896297840749370502037375444879559409971081751294849132647239450012111386207201875712049228333727734013175772072093582900509562533904134254869167434902408048496494091911652966587111343802217267404195212702781326801391674795193904645255290741211905604610167259364227308808377225717377503651194529889605472828218230567916242541831198860179579842015793963020629695064676380025176479159664786257941501949466787555119718782738887766136905535510426656312093789160856451376687825137105181855139280440735504544211812599491062275903973076570167449303701913182895641216598114778699315824667723395034846406945487464901040914483876908703286580645083687373027026049577335472965099271953642543499363955719589477090957339908947047232207216666920146294675220870535548109834798549131183429850992797010174977651623571065763767804975539400187031825896776399877363088430814817559648263307333399483979582830132047064686040394989665818802722189533493203101686917197634787570196561304281040196644909352775570745036557352666952979279783178686086015045152770659011603123474536273869786074113943540711704911025921304682484744072918861424667111515930250952859857004068505189938508075326849776374095192431818915689385456962877591326035126012640693371853407226571392769068935700657440079231570595184857731215967852654850323255761333903837380762529445099513199656287946561840379813878278041133131458880904404521311199249611870860819220284057813506560479409887389755171976596392170142349907919723397564965820117994731538430000174136336751023448468757222878264732270484118473420651200409923768663174262472355631383098432081052978430218417665002957448401178099348752445674141990101424094217275368802144137861908664515762946700231710715583140860171564323908710223114150227696156681)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece686_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece686_q852_oai
