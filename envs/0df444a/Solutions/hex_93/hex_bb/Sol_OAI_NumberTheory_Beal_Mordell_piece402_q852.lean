-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece402_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:26.225185+00:00
-- url     : https://prove2.me/submissions/ce9ebc3f-d75c-4536-916d-e960b20ea93b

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
private theorem piece402_q852_oai : Chunk 15226061380 15229725913 :=
  certify 0x300089000115d31fa055f63c93ad572c037ffa5de0a345f0a462480462cefd975bc2b0e4672c0d2b099d820d918d0bc648131f7ff3c950c3ea80f1c00efd4eee4b4e32bccd8e0402b822c249ec84183c70181804de0d64732138d0230c9021adfde54302d4cd9ab9205a0284f1a743e93cb8c702da7f65b35eadcdb805a76a3fb201b31e97c50064e3d9264f17c5b80d5b8a941f1138ea2cb1c0302751afb78a50fde8190a40043a3c9c1b2fc009a2a7cda88c05c6f8600ddeaa8f2dd85fd7f0401bccca5ca97c0fc37e0333fc4909b3771fcac301ad8f47d4bd71191e6181b5bd0a5e926fe636fc05f08331cc492881be0800d12bba7ffdecfd8fc070901f7a7d195a225e648055bff28f6c83b6d6fc027e73c49c507e695e808271d340deb6b599d352c0db81f2298128e613ee281314269924188fd8bd00dbd30cc59e10091ec792002a436ac1ceb12cef40bf11d820b7114d3cbc64819c04eb5c06e2484bd000d9880c78103157203671f248f397382ccb7240c879240e0fae6e00e0811374a50a842607bbd00790ac00745f8cfd1ab9206e93c9cbe59fefcbb0252551c296efa4fbb82013a983f2db4465ee403a5080b8668ac80de818e7e4237e861da34c91c03d4211f2b83a170b8ba4807ac7a924f30603aec03c6eac90a883f4dcb06480fe310436c861aaeec0800638000780064800063f3645cf5ad9a770d692680b4101d4912cf12149c6cd018829a922fbb7d88b62a58069e572a061db33146af2c032f645b1f9557ddd7c59600c256713d89951e11d7cb032253c4a27cda44b958a04c542fc5c55b2c65e15cb00f660e63e2e93ea8038a035c5fef59bb3d1b14d14034e516f08a6057df0e280adb959bda40a08db5332c07c0cb18e1c0e99f91c8e0076909d0af74e02b5ac700e49d48e1a98d30b7a06c4a654fa8873570d1c7026c21f51c97a8b01ddd92039d2c7c7ee7a3f5d20f240af41aee363f7e32408603d3201ffe695ddb7e9c700c4099c57260943396e380953f89f0a73371db8c501369200b4bda88eca618088b0fe5b37dcdcbafc060604358c99d94a5a4c52c300e688e4ac9743a6999e3818e1b14b9cdd0f8fa2c50073b973fe3c483b1fb8a0160e78b125af323f371402cec92fe0e38ba48e0809eff14197bceda86b0c040ad61b2f8952883a86045c4d9949828c1a12c3030ab028ac98d52901e18109ddaef96ff89b1870c02f21e4a13271af3fd8602d3931a431e9a0a8843001a0239d282c47385f80241ab5c10228adb9015425b6878b1306218206cb8181dc78c42213f0285964e4b2a93fd5d8039b1fd4126f3cd2841001a25bdae48d016d47565809d6ceb2966af7d72fc03e0a09809bddb9a92081b7b2c41820a245346bb2c03960360ada08bd19e806c779c23b229b4aec0d7362d191d376f528a496006c6faa36a01e0b70387a2b588c94ac90ca8a00f51eb23b56a625af403860354cfafae16e01a51aff4e7e29b52f409e5799aa0440d78beae481dd79b88a09d4d6dc0f8a0ac1550014707602ba9cfc8668e8d612bc701a2691149142d4b5d801f3b51844bfa53d3c10161ccd04c4a2cf15d80a0c08d56b21648858f6fe0806576709813f7fadc080064800178000c8000780002800008000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15226061380) (instOfNatNat (nat_lit 15226061380))) (@OfNat.ofNat Nat (nat_lit 15229725913) (instOfNatNat (nat_lit 15229725913))) (@OfNat.ofNat Nat (nat_lit 3521595431274812996204469092806400813018181092263629926534275786838946359162446303616441019244700854798257134457197995976879560649700552530856321765042165870462909667905946335175536660782196950196902030290128595326751319888011330610628974540533277599947526213621155996308613799396146869108189872442111607900395876849913204252881593871999623237938278816025461920966830548766271326988114856498137929281494813441702557605099817470244409451420467480570729094228410400553420511777937355240276247356667104349658369096667058742625046241580408330555776470855374710002210892454728187227354531970128357221120958427712530580445633114787730078307406118236896510799451524477832013020261303255241647960649583006841355207440003477327119572148957200591025651602494106502774386546835729773709703054011631832192353125616443584704009611692252178969385533457551521811603815160564063041341171162886599964673747421293704595669321228196271321175132117403762698463065866667198157646877452597958673687439822067328916271500413389982383158384719101160763944351027494976078265943655291376773490869954419214735307639410595379974758810221537129221687749418370060960756244394578520155588764047666676229459328279182433176590820869457483991190456777437473233971537251571605695981768800958150390912756580748066622029731635398112484617003702184277103909702849551367305095720592084180895536907914708596224583539747532410903748165061129553506591997325040238504306729655946217068595503967599793540954650753726338439759137241166279596983959880519073366207427415318121175013690638517388735699645243791574489725007742325394622534374535732861695066497556597081052722676562466618970668099003991760426770624948925071603617405280026441259336358896022281839522357871143317475841450179539827411294735098546333060435463104305241976521250260853633371050489077281526302834681707438463153946473818963961314616465799279873684612805130357195565038855072154787019597756644115284458709679052949631864558889109279071633172799097472401753877433847186230765220821436686489002683330350714701206497738330275072614273795464022849447006215470323946019825965119645941926951878947196101814671503175114053392377454482461574492842724857122000064952317580431242436111296786506064229668495064314033349287803123626618644226933998708635017834608209971478176115610547328195721667591716001679698212293412385488330303896957782446206943469578413328059585895751330880619079745439351137252956533488305650746792101696600587177394637631490668083496939441225141690764765013125280895010502853836716488638652130266080814002300293746930245296604811471304322629610221950776838216564145640178376832765427354762296043032706445036266460847792463681956596514498517949450377982442051068880245081483993810920165119469948817691644300396199413305115810410144788629288882203417119390276723888433265894640292750276689923) (instOfNatNat (nat_lit 3521595431274812996204469092806400813018181092263629926534275786838946359162446303616441019244700854798257134457197995976879560649700552530856321765042165870462909667905946335175536660782196950196902030290128595326751319888011330610628974540533277599947526213621155996308613799396146869108189872442111607900395876849913204252881593871999623237938278816025461920966830548766271326988114856498137929281494813441702557605099817470244409451420467480570729094228410400553420511777937355240276247356667104349658369096667058742625046241580408330555776470855374710002210892454728187227354531970128357221120958427712530580445633114787730078307406118236896510799451524477832013020261303255241647960649583006841355207440003477327119572148957200591025651602494106502774386546835729773709703054011631832192353125616443584704009611692252178969385533457551521811603815160564063041341171162886599964673747421293704595669321228196271321175132117403762698463065866667198157646877452597958673687439822067328916271500413389982383158384719101160763944351027494976078265943655291376773490869954419214735307639410595379974758810221537129221687749418370060960756244394578520155588764047666676229459328279182433176590820869457483991190456777437473233971537251571605695981768800958150390912756580748066622029731635398112484617003702184277103909702849551367305095720592084180895536907914708596224583539747532410903748165061129553506591997325040238504306729655946217068595503967599793540954650753726338439759137241166279596983959880519073366207427415318121175013690638517388735699645243791574489725007742325394622534374535732861695066497556597081052722676562466618970668099003991760426770624948925071603617405280026441259336358896022281839522357871143317475841450179539827411294735098546333060435463104305241976521250260853633371050489077281526302834681707438463153946473818963961314616465799279873684612805130357195565038855072154787019597756644115284458709679052949631864558889109279071633172799097472401753877433847186230765220821436686489002683330350714701206497738330275072614273795464022849447006215470323946019825965119645941926951878947196101814671503175114053392377454482461574492842724857122000064952317580431242436111296786506064229668495064314033349287803123626618644226933998708635017834608209971478176115610547328195721667591716001679698212293412385488330303896957782446206943469578413328059585895751330880619079745439351137252956533488305650746792101696600587177394637631490668083496939441225141690764765013125280895010502853836716488638652130266080814002300293746930245296604811471304322629610221950776838216564145640178376832765427354762296043032706445036266460847792463681956596514498517949450377982442051068880245081483993810920165119469948817691644300396199413305115810410144788629288882203417119390276723888433265894640292750276689923)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece402_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece402_q852_oai
