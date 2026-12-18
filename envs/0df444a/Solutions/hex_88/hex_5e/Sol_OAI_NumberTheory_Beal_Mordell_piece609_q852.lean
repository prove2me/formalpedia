-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece609_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:15.986432+00:00
-- url     : https://prove2.me/submissions/92a318f3-7091-4dbe-adba-da2535f12c4f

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
private theorem piece609_q852_oai : Chunk 30823652272 30838165448 :=
  certify 0x48bfd7923827431c1dde58042de708c51b09fbd5b1c05a608956c465c6d031e4808e76c05132b6e7cc191c0d68142f85855988f7e04a2a6ec8f9b4850ea4302bc380e44a685ba77a01b90826624065d9ee4300e85c5f0ab60d6772028301418196499045a06a1c83ec2cd00e0e85c3036047b8782064ade229fb076ecd27a3340bab021473b9e65d5e80769572f849b4b047c1032d5a78c20525b537a04001cc00094001fc00080322890431be7f70481cb0070d36058f14b6cb614e581dcc2bdad84b1775c6c5006bbe9f27167c8b576792019b5d8ccc39c763637c700c56086e61437f7b4ce380515424638d59dfbe5b1c05279a42f18d7ecf47e2818fa6ff7eaef77b53d0c01d49c123fb28f1b76007bed8c95dbfa237d3a93403cb51c1bdfe6fd37a0801181e7ddc055364975f2c095f81231f3c43c5de806af18e9692b469b86c50181a8bbd2350a0624a638058c32abfc978bc56f1c901cffa6dcc3114dddd8092a1097349590ccbc2c90055ab8145999291b80a0c0506002eba085f91996639c3019935ea764395ae720004b583985393c447f14028f671bb0eb5fac9ee28059e24e3bbd7c00f7c1009c65ab0c3b82564838a018911b7c3060e6021e57ce7640b3cb62c4266eb3dc7c6b1b73b709fd755fcc502000fa0003a000f6000314f818321cad4c14c5365800959676a17e1884aaf1c0cac37aff03c50e58e6281fccde5aa1e2387898c5000fe007d79cc732e8e18030e728e3f5d6e6a4fc00e9f9e0410d4d9b085066806a1ff21b850e041f43c900f514711ae5bba17200145fc78164b581cff924036cd1db3851eb4fbae64800cd9707601839b925c500428f0719d0035772068d4f7b84f531556f400fa1ee19d21206d5c86015fe84cf3759d08e1b0d3403c95c6976378aae4e08075da0f283098aa0565b73c0314be3b4a15c89a7a75944f4709d8c58b2f1c060692e31e59e766014a0da45183ba54a153240140e2e1947835185e8061f4d114ada8b828384d935c0ef8fab2d3d8a5873000770001700075000132c8ae91311a16b2fe71c0a7e2878e9d8b16c590a48013ba36651d2d486d0b1c08810f7008ea785897e0590f6e89eaa87672e314074fa1378e245946f7e0146837516b804335f4302bc9d2522c71430d5f807d31b60dd05b040595ccd00c33ac03b0b977d37a00ffaa0f70d632982bc300b168bc40326bc917a073ef4e17dc312ce89040e684c9e3185695a807f829d8c3de24ccc70c03b8d4b28359a2a9b7e01208991cdc83ecfc265016d7001110787741e1d97c944226ea4b516a7308153c037f5e0f152320dd75860491ea12ef76430ee400022c635e0cd645b6f49e8805069d228dfbfacb5800388000d8000d8000580006800048000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30823652272) (instOfNatNat (nat_lit 30823652272))) (@OfNat.ofNat Nat (nat_lit 30838165448) (instOfNatNat (nat_lit 30838165448))) (@OfNat.ofNat Nat (nat_lit 183956349601035728743802113218979407152455280859048184655183164741261686855850612436349962582869510441137078706097047479532390615189444942738452793712706174614755191252601079303332621244292577399462277715284198410069662487146162825436586024618812330373342351516765593680777551458705321126661270929640308119255972920525550131524562095350040419157111026615557431168698313580342639879767204776314534273992120166269637790710585831030593763181514813601532445452365639226711408619247222613183466832922997108025772575916809353463387767552301846466533094107478101165576627002479125306895617760144735390935559823993863535956743047235548609213017931972864096451250962963423836276491400169491970224061257440900803560283376643440375746395652739327275305691577855028545042219056493108523990432728491955414690799081263702682691790482739449888431409003246166640780948085109975340230879986010026142730301291548026113243543891033846566827338521372887008836023211333075598360830509666930816983598318195983497015010750985424048440764298344513743305022982308404625447247896365662920946095633672721594830112962644274942049707541086045696268819295459967895403345374746376260303261999108074804331561343015671927270538751726017834047745844445743281702804905163495135674644852397652747585376410801795077268565058071345285769271752873921826917699875384621029428553298314471863583759032999653975020432383181817326787234008802495009053521614750017657286063261636175710057582521457485551426890963355440481135007850523883008429980814786019965127044773648357421244607719675915798724719670895781504314908373547428046878649525453753852690072485354690637059103555354953021228844742107130325221252301185931205678766478033367762313479282096527593330146351483654584221555479976663068766512613552308234056393563196657476444171862066374581687951531267224273576205690819423673829753755950748209192148974658557105255481157489989300544033332014490186227330084216499086686497374585330608387910965907600370289828236976603659821128365209448534758679378007829326893468033557893345236121599942191485579843902884231552609223574624030240035002026796336710499753983235994695141158281026981304970674669161226544884599923467630979407922383516139773879004858146041160200593108344540335659155796315120458906020309452937074878071642063565199691153288598637659426401413440231520191952204225673605324462425060675301848233283508790955255001193088342430318599) (instOfNatNat (nat_lit 183956349601035728743802113218979407152455280859048184655183164741261686855850612436349962582869510441137078706097047479532390615189444942738452793712706174614755191252601079303332621244292577399462277715284198410069662487146162825436586024618812330373342351516765593680777551458705321126661270929640308119255972920525550131524562095350040419157111026615557431168698313580342639879767204776314534273992120166269637790710585831030593763181514813601532445452365639226711408619247222613183466832922997108025772575916809353463387767552301846466533094107478101165576627002479125306895617760144735390935559823993863535956743047235548609213017931972864096451250962963423836276491400169491970224061257440900803560283376643440375746395652739327275305691577855028545042219056493108523990432728491955414690799081263702682691790482739449888431409003246166640780948085109975340230879986010026142730301291548026113243543891033846566827338521372887008836023211333075598360830509666930816983598318195983497015010750985424048440764298344513743305022982308404625447247896365662920946095633672721594830112962644274942049707541086045696268819295459967895403345374746376260303261999108074804331561343015671927270538751726017834047745844445743281702804905163495135674644852397652747585376410801795077268565058071345285769271752873921826917699875384621029428553298314471863583759032999653975020432383181817326787234008802495009053521614750017657286063261636175710057582521457485551426890963355440481135007850523883008429980814786019965127044773648357421244607719675915798724719670895781504314908373547428046878649525453753852690072485354690637059103555354953021228844742107130325221252301185931205678766478033367762313479282096527593330146351483654584221555479976663068766512613552308234056393563196657476444171862066374581687951531267224273576205690819423673829753755950748209192148974658557105255481157489989300544033332014490186227330084216499086686497374585330608387910965907600370289828236976603659821128365209448534758679378007829326893468033557893345236121599942191485579843902884231552609223574624030240035002026796336710499753983235994695141158281026981304970674669161226544884599923467630979407922383516139773879004858146041160200593108344540335659155796315120458906020309452937074878071642063565199691153288598637659426401413440231520191952204225673605324462425060675301848233283508790955255001193088342430318599)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece609_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece609_q852_oai
