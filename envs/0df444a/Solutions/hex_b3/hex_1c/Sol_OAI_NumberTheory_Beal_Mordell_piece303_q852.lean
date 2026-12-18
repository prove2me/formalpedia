-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece303_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:41.240166+00:00
-- url     : https://prove2.me/submissions/1519ab85-2f22-448b-b11f-271a1fdef5ef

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
private theorem piece303_q852_oai : Chunk 7723786868 7724984640 :=
  certify 0x2e7c72f09328adaa930acd02bc7f44b23be05b17fea581b239e032c79d1b46ef1c066faa3f89ae1bbacb439603a05715587b486099394b02cabfad3731ade1d0a8920100bb7eb0eb9f30438b240ebfa9930dd8b0f80c4a48035ddba9185c4773709c9017d642455b95575564292001ffe52939c0989abb3240558c9d8e7f05b974ecb9600b7c7f597b48234bcaf24088ca5d83be5edc507524813e160e8a5db9149bbbc90323646288e72403256180a848bc6f8c18063238d2c07d2262ebee252eb24b8e036d84138f3cda90d573240cc89fa3f6adaecf1122819310330ee2e769611fc90207de92c958ac6ca59392021fdf3a18efc6fff6ad2401a00610e32f6b588608e051e4e421acab27c0cf14082986bf7c7e9d22aa5e480f0a089d8b40273975872c08f27d1d3ae5cf03c4424802311e22d5c2584aa0450246dcaa0998f4ec63b59201bd589acd5d9859803140326f3832298a47d1ba2813f32fae6dafd8ebbbf1c056fbc9e094403e6bbfe480021d8dbb6db897009c5030c2a556cb4027a4dd8a03adeee88d6380c57f4b240820e22059b5e62afe28e00bb780ab2341a17d0b14064353aadf0cf058de80c287272337d8d330c31c04f7869a2bab67f4c82280cd1c7cebdd12dcb870c086cd87a669039401bf8e068fd2d78a42564bc9f140c0cc9e80d109187fb8601fe540d423379df883140633668df5c2eac648e280ec9d9a1e34156dbf591c01850e84c0287629be081717b2f76601ddaa824500e13ead6a8ba6263bd8a03fb97d032d0c66179b1407d2c6637782be05de78e01ca7661c5b87625ce5140a3e5a8c5b18752ee422812ccf1f5f551174c6fc087eb066884ecbdab7e07dac1eeb1c58ad2db04065baac5578e9afbdb860020bcef7b54a23507040134ac737baadb143608165b389259c9645dd410129c2a03b8bec188d6181abf2ea15d72c87f3c101721edb6af610534e6180b855216ff896a13150c09fb6d751ebfd90a0d8601f237c4462709409b0404ded2dc1e0395b6ef8605fee8c26ef8be82ab040729444acab62c4acf86045ce237df17f5261f430168d686e70fce231b8203f8f18b3657019b6d0404d356389b0df174de80a05fc3fff262f63ec101d9d219d379da820b8206548b6a242ebfc0b70403ba1254f91cbabc260812070ef3d666f0d1da6d4d02b4435d89118b0d678206b43dfe084cd86943f01ce1bffa36106160e82076560f07a5669b74f40fa16ae2aa4d05f97602465eaa60c50e9b13cc7002d8ac5387e560935f8124dd91224d1bd75f1cb2c02ad04d931795af69e81ca848ecfe436240bd0334db8ea602a84389f805d23d37ab2ed742afc0278630662aba64737e06426c5af4f77a72afe04b032ed419cc50d61a57a040eb78b1dff1bdc1c344b0273d312de05d91db7a01e586f4be35e03d13f010593508dbc166de7a03054e9f9f313fd24f401186df8b23480519e81b3d711b391fc2e074a4901976b7cd6821b2d01f806b5db229a8c1de82be72c00652dceb276c600de80a0c01af7fe4d80954d55e8180a24bef819497eec0951ef8b328fe145de80b2374caca0ee0197bc501ece9350aca642425f8116514429b4beaf5a7132c0ce32ed422f52f495e81beb131f9937990abd0026f09cc91a4772f7a04070705af3bd3c8ef4037d8d1ebb756d3b9e8133811f1d1a1cbd32c14903b8830fbb2e8dd41d81a0337f62cb9f5ccfeec90135c20bae336e1bf7a03704daf2c31c65ce3f00248848b3414085b810017f000290019500024eb17cbb40d002fa1b36f3c0800cb800c28000f8000b80002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7723786868) (instOfNatNat (nat_lit 7723786868))) (@OfNat.ofNat Nat (nat_lit 7724984640) (instOfNatNat (nat_lit 7724984640))) (@OfNat.ofNat Nat (nat_lit 9354882169473117149813810444673282008159734602558903577530002740287156825213466656937023147915447195319808541714904027979612052381158502761320503073731364982037492371511466827627146206070137312035053916143695049406209788130561681001026523903129511221993238319566588937701979949588776074179878458226975462502707278811867541406304735895327053590482620551321548096551864088746490961188506527058812619075828091794443972782989414303443393725519669771848403957199968869742740174242451909102630572584192178521695241622186723189458252322241518449283866656333053130546492946871282145610325847415367827028503437881984463367091528091680226727768733438340965989678368046334873650502066360318245235079654717097877221148343660814493635034504253726046629485717366782806192834314185750075457232567774148249519837734071900549825785003343979975722204569917564700845410541328927440809863840557740594754590721128356876802218202622344547054451385371345803840451213424230858519743816336482031851434450548019737405580785032320205438249430805696339912785630552544029544810487351508393298970262319592624438543704236060069623224772727256475132392837430785537588726852620349750759857803914357959269704370830635996478745707988617452509559189225238063475700133521757629537419876559240600924664614040365928572607074349701652312679486671035927818683426528881291088478350986010371263936649301614265540698321842613326736328518125579565949823731255066625520220463300633900257367154530603314434017314194063347687485314130715941221558196673081359563473701554272147433045281701474586920471237877286637542413918282007118301456451898493705048529198844919929364843511409074797790102709775818136076461086396395768775840685547098388257452468201592366169743939887008432609171894261954061426948960452436299432964303188925975846135350413651831382777885674000843169606723356694603144879864009766977078928682777308341572932707616197404324606739140593384255058546589618952192875789011665722292714226760358079827998299502833572234416183973574824616468240146742542428904177834660386554522029228410480375179316583182016358877008807824214448416334145304225264178693888962625416465193481158965816886465067203680966381096388738750105889120500039804646760686313763546272821171436952073505956423977041956347181314900896034862393791845198278655172642390108452876791869923911655740979504405868154838336478419882891278949307892842515692167389393188194223333360903378887492684599456550433441913721391549536555142377180575850610644143344390074132831505999297582633658347251421015403554526691128713768573184957612213869139194109806920310264514404077084701476503626451283765016069385854193288361145104305081604270056550984697685388883576604276964330913719304758015737437985708321395844745889778387282461004813335820262968594174097685772652520040343927546648810216347085213574968617848936234143071611087287209750979780264927766637205855456530874238033999883957956064394971876920556152005534959467590125348371678486194572035838583109748115516110471042341176302639542988751869946653413364674353735873914244886290009337899600246802141632242961042702874727714823035947306392700715126546822564675585) (instOfNatNat (nat_lit 9354882169473117149813810444673282008159734602558903577530002740287156825213466656937023147915447195319808541714904027979612052381158502761320503073731364982037492371511466827627146206070137312035053916143695049406209788130561681001026523903129511221993238319566588937701979949588776074179878458226975462502707278811867541406304735895327053590482620551321548096551864088746490961188506527058812619075828091794443972782989414303443393725519669771848403957199968869742740174242451909102630572584192178521695241622186723189458252322241518449283866656333053130546492946871282145610325847415367827028503437881984463367091528091680226727768733438340965989678368046334873650502066360318245235079654717097877221148343660814493635034504253726046629485717366782806192834314185750075457232567774148249519837734071900549825785003343979975722204569917564700845410541328927440809863840557740594754590721128356876802218202622344547054451385371345803840451213424230858519743816336482031851434450548019737405580785032320205438249430805696339912785630552544029544810487351508393298970262319592624438543704236060069623224772727256475132392837430785537588726852620349750759857803914357959269704370830635996478745707988617452509559189225238063475700133521757629537419876559240600924664614040365928572607074349701652312679486671035927818683426528881291088478350986010371263936649301614265540698321842613326736328518125579565949823731255066625520220463300633900257367154530603314434017314194063347687485314130715941221558196673081359563473701554272147433045281701474586920471237877286637542413918282007118301456451898493705048529198844919929364843511409074797790102709775818136076461086396395768775840685547098388257452468201592366169743939887008432609171894261954061426948960452436299432964303188925975846135350413651831382777885674000843169606723356694603144879864009766977078928682777308341572932707616197404324606739140593384255058546589618952192875789011665722292714226760358079827998299502833572234416183973574824616468240146742542428904177834660386554522029228410480375179316583182016358877008807824214448416334145304225264178693888962625416465193481158965816886465067203680966381096388738750105889120500039804646760686313763546272821171436952073505956423977041956347181314900896034862393791845198278655172642390108452876791869923911655740979504405868154838336478419882891278949307892842515692167389393188194223333360903378887492684599456550433441913721391549536555142377180575850610644143344390074132831505999297582633658347251421015403554526691128713768573184957612213869139194109806920310264514404077084701476503626451283765016069385854193288361145104305081604270056550984697685388883576604276964330913719304758015737437985708321395844745889778387282461004813335820262968594174097685772652520040343927546648810216347085213574968617848936234143071611087287209750979780264927766637205855456530874238033999883957956064394971876920556152005534959467590125348371678486194572035838583109748115516110471042341176302639542988751869946653413364674353735873914244886290009337899600246802141632242961042702874727714823035947306392700715126546822564675585)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece303_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece303_q852_oai
