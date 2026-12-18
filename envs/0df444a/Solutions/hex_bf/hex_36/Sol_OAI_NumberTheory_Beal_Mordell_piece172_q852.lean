-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece172_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:45.736773+00:00
-- url     : https://prove2.me/submissions/f7597cc3-cc07-46c2-8e77-21ff54385e9f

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
private theorem piece172_q852_oai : Chunk 3817649184 3817692048 :=
  certify 0x58fe5c852a28ee2eee181bcea6263a4ab4ea9c100d08c0736852d1529f81d8888f7611b1a044fc0c505de46f6d29e915a6a680fad32bfc4f77c56f681d3c03d024cbda8a17e3ec0796040d516a95c753bb5bf00a9155b6b3b3a8ff477e58113c36ea1922793ff410142c8114f69ce0a520a380d9d928210e6ef5ab27d2c02bda5a2afe4267c158a480fbb6d2f156b859a5aeacd02557d1f0f3c59375694a580c1d8efd93be12739005579069ab79cbb738292047d708bf396f2233b0251372b4babdb3d1c5ee580e5531c99bc2df48879c903201c7df5a179590768a051467eea2c33547987470182db0df11e55e8d80992060da3383b31084d3b01a1fad22af09529eb5b92032b53b34fb6347b701e3cec0eff200af9fe29206231d4aa118dfab5e5140cb366e6614377cb57e060a66d82bedb4d350914034d5795b6ee6ebc0fa280ade4004461dd595c3c557fd6c076cd36bc12e2b59c7f8ea3b7c5cb75f66b145038d4f2aed5b066206acacad8ff2e97d670401dccf5038751d487b86024963034fcb9a3dc5040a19743fac629f2efeca96018960175813a0cd40945863f179cb605bf8519e07ed6a1f642927979bf01398590c2796fd31286814ab80fad5981bf77e2038f01549b444f5b37f1e4a920620e3667dbaeefd45040592ae0b321d25875303dbea81077809085c7ed4b8f16bf55b0b7b1ea065aa381bb4074b94fd98339022102e49fd1af8b75a8a067e1086f974c7737029c73a0b9f1199f8d7a38195e06e1e96bd367bd006afa91131ec7058466381f951b8065f5674aec064fd3920ce36f695f7a4819047205e9a9bf024fc057b278f26be32ea77c712a600fba0063c73d532e5e514de6e794786b84692051db1a77c59a959cf404583d6c8c7c6fa3c816e9e01a14f760328b4c3be0bf69b2136c8527ca8e06ba89cd924dc67b2f40a4ba6b9435e9cc5e0628117357f17ebc640dbd00cc106927a1eecf1968a01e09981fd09d14d40866e07c6d1d467e760433703e368ea33f3b02534c6e702ec8f80a0659a06d85121a368a09a35c3010cb38a5208b739d4a5e064b2045b9bf1bbd14f40baf8ee7f009916d0dffc24b2e980dcf4abb18ad8bb75ba38291c361ad6ac67e681b37d90f3927f622fc10140f7ce859b58c954701619ad814dec6d09f2aedbb8f9114958ed5f585d67820465f8ea511136c34f8b5a04119a0fd467e014a282bf258fe9192d3e7256409c33597cb58ad69c7ab5dde553358e80d4fc02a1c7c751ffdad5d51829aa807bcc0d262fcbd4dbb5d819e55d645dc147e021f6dd2bd11ce6b6bf03e42dbca2cddce69d010a9856ad29e4471a5934089d2894aa19bbfa97e01379d7e892a7243d94178bd7008a815293714ed97442a0950b3e6152ba86f4d01a3102d7ae33901305a38074e83125d860fa93d0110400c31772b2589a9b6a203bb36739f9c64cd371d3a7f629fd9eedfa8e960502bc7d21032abd49b11d7cf0c936625a9205c70b5f9f0e4be2254300abf593ba8ee3ac90671feaa006353177b14a2fce3e44da30ff5be2acda8400aa607677c1c6fee34c354959774d0c013d7ad5a48060453a80d128ba37eff8c87f765edc2c9200c86745da14fa4a3af9e3a164081f804b7be7097dc7a7ff7647d1990fc2ce3845100f1ad0e4a105f61afc5753e63d8d4f6f0c3b34016c7c9c490cfa80d208081851a2d32284585988944d903c831cc840063f69d9b037993ef359cbe805cb030025fc8f8149767a9e48ec338caa989e652c0a5c2a7fee670c0276030301de1c173e2bea61c3030345bf31ce06956930954f1af7949f0750c00904f8ae947dce79e80376cc7b587b45896f87f510235f40e6cb9259d03836045f3b3175cc014b009150d35fda955e17192d761598bf7233c901a6afa6aa49a0254ab8a073a6bb1e028139eef403eb8df9687ab71762866792c814ea111e95e8d6ab8eca0a5d09dc4a218f7df79a06175621cf5e2aed8034d3e5cdd6a88cfbda5801ab1a86588a8b8efca24d8e5bb80638202df8fe16e828800d0800138000480002800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3817649184) (instOfNatNat (nat_lit 3817649184))) (@OfNat.ofNat Nat (nat_lit 3817692048) (instOfNatNat (nat_lit 3817692048))) (@OfNat.ofNat Nat (nat_lit 7561147509089970761759209927530826094585510066549934449020390711249841196623309635017970465646029459469731667457987190275367055882588239567057582340890189399195267470524258218867267221342316729012532738721682438066226421807901939527516561940768436354218432682859236791052759634437138840556389202915820455886079204315634020512643645088252130939298738289108069919118437643240170612248809206978651949567027268676219551636157874198099150124528218470141394142158473676350791345006225068416010369265243471881276194923386126590061472261743280791036042101539216751491870834267984890197432929615597678586445178860738945139588449395527153690613466971601330859725056057123737863788580769621413888803001438579966884176534502147704280512429274211181702625345899088641365721146849413957898177546844342836919863615122384373696006396256472754029653239894082866433828516695293106121476580465706355427961603996209502084621534451364593606432468676878343151194362391880552143650805240927672401705445236579440666369525725280568450914727377338189551272348388022989164987639459529169520445370363184214416167103792153458673676043591128911687111346928173488005925275750130753027170441636709204156451665789966963405632982159221502224675086145589296254588195020667845442606556164631290332551900055070431223009325641445513466994703559421391613881536893553926373581922383920518424804776006586164659325385279271068071662314946609378950110541236712345406941973957143566664752290270063884181982430628741715559935298781634645525723069574465599414537161405792100400270153665874705766637295458191567562826695169054550347987498552198051495664015807813939798559101046726718475045207721696451464007109964673793134556950383507410454234003592891768515842005029826541015765105311415765879430253361519661109486618677623605171324253396321186480211646478268104470764390545608988441404788280313584293258709611447841047477719171412771322445852775132635223034941603345235629704373090863295632883345624264561884812200490052820552385892808569471296061976574743498651303575194564224626675966325056052410079602757780482390438238135294260496196062681453804771681254540794937070567160460809729977900359779307238906819848544044807086550922655476353647254740520184520254383122498893535199982609385484293065142680439518502655351201518493280354484466210408594857886396768337160314858584018483781953998878871927672841902404341994139805507620950603335919007045119536729870681737278984715389209578065274489753886690060133612495584612202460734137069535823304576403281557568211017293959424047432778468655927395585745461249781457427038247788359142477249293054419145279571251688844923440554940694234882406059859311053381636255315849639784329486053591468827975636507950897395019075441668505102734546733381598697984807159153214218090877913820181799717460145254572047527262276870223194884740035591314138745896597700214392283658474100186857259984573840347738948828426715534738777870966388768054530291869076807760096000894371663638960873459487786063203553503001405150971715879640086877894996475399308028769262001248878011822336759243827840347914859969226928514352930677150994366015388367283919770227725135616204008183244999267216695434514749281661625237700925069018105810825300632682020740979105916998681952097057557832830912293784008642840687212088858687335782515911396988790314634603689506243527158502868445956882441513768243415287884799456190714072016284316156848272694393092454084591421054343419101470394250263020625782568563135219874964270547663906536728928505825298498798288442131170325013898473349652708589568) (instOfNatNat (nat_lit 7561147509089970761759209927530826094585510066549934449020390711249841196623309635017970465646029459469731667457987190275367055882588239567057582340890189399195267470524258218867267221342316729012532738721682438066226421807901939527516561940768436354218432682859236791052759634437138840556389202915820455886079204315634020512643645088252130939298738289108069919118437643240170612248809206978651949567027268676219551636157874198099150124528218470141394142158473676350791345006225068416010369265243471881276194923386126590061472261743280791036042101539216751491870834267984890197432929615597678586445178860738945139588449395527153690613466971601330859725056057123737863788580769621413888803001438579966884176534502147704280512429274211181702625345899088641365721146849413957898177546844342836919863615122384373696006396256472754029653239894082866433828516695293106121476580465706355427961603996209502084621534451364593606432468676878343151194362391880552143650805240927672401705445236579440666369525725280568450914727377338189551272348388022989164987639459529169520445370363184214416167103792153458673676043591128911687111346928173488005925275750130753027170441636709204156451665789966963405632982159221502224675086145589296254588195020667845442606556164631290332551900055070431223009325641445513466994703559421391613881536893553926373581922383920518424804776006586164659325385279271068071662314946609378950110541236712345406941973957143566664752290270063884181982430628741715559935298781634645525723069574465599414537161405792100400270153665874705766637295458191567562826695169054550347987498552198051495664015807813939798559101046726718475045207721696451464007109964673793134556950383507410454234003592891768515842005029826541015765105311415765879430253361519661109486618677623605171324253396321186480211646478268104470764390545608988441404788280313584293258709611447841047477719171412771322445852775132635223034941603345235629704373090863295632883345624264561884812200490052820552385892808569471296061976574743498651303575194564224626675966325056052410079602757780482390438238135294260496196062681453804771681254540794937070567160460809729977900359779307238906819848544044807086550922655476353647254740520184520254383122498893535199982609385484293065142680439518502655351201518493280354484466210408594857886396768337160314858584018483781953998878871927672841902404341994139805507620950603335919007045119536729870681737278984715389209578065274489753886690060133612495584612202460734137069535823304576403281557568211017293959424047432778468655927395585745461249781457427038247788359142477249293054419145279571251688844923440554940694234882406059859311053381636255315849639784329486053591468827975636507950897395019075441668505102734546733381598697984807159153214218090877913820181799717460145254572047527262276870223194884740035591314138745896597700214392283658474100186857259984573840347738948828426715534738777870966388768054530291869076807760096000894371663638960873459487786063203553503001405150971715879640086877894996475399308028769262001248878011822336759243827840347914859969226928514352930677150994366015388367283919770227725135616204008183244999267216695434514749281661625237700925069018105810825300632682020740979105916998681952097057557832830912293784008642840687212088858687335782515911396988790314634603689506243527158502868445956882441513768243415287884799456190714072016284316156848272694393092454084591421054343419101470394250263020625782568563135219874964270547663906536728928505825298498798288442131170325013898473349652708589568)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece172_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece172_q852_oai
