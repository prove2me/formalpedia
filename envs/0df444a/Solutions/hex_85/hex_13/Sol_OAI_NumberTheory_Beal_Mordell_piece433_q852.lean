-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece433_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:23.655943+00:00
-- url     : https://prove2.me/submissions/ab1749de-cef1-4e86-9d73-aeab8c8b1099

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
private theorem piece433_q852_oai : Chunk 15518944552 15523654580 :=
  certify 0x1e484e543043d6dabc62803b236206e589bd5cfc03e215f906052be8bc164803f7cd2abd1e6045b3ddcd0004a154778298d96f8d2ed2a7231f1afa30c01936ce4af4dc7e58542c8a6062f87431ff0a3768ea20c266c0878de0804af4abc82be33cb9012dd911ee3cbeaa031939a06870a53660107de5dc3008425b772fe9292b8c967a2064684fc68c09aed2000720003a001b6000337ccfd2e7244bf3036392010c5ee6d09d9b8dc6bccb02388ccfd72161e8088207242f9c9f2e5d686fe32408c82412a260d1408d5e481386312c02cfeb577abc901126e68effea8ffeabb9201b613c9f94d32a2f18b24018e2bdfdcdbdd182198e072c67da721e755ccdfc703d26ebbecd20445da6181b9ec618d3882156bb0c009efa76c45c0e51b66280f4e7db82e837657834503007902f440065f1318a00d866fd48c4cf01c3c301e6524574b0658474e1805f0da524bb259f67c10076943a6a98ae7d27820014a456cc9033f32504019ddbb4fa57b5a6f72096012672225d8f2db1b3f0054550a2e221ac2ab98a077a1b7ba044fae09bf01285b7442faffe0d11d658188d6a8ab5473eca46b1c09efc11929110da3760105479bec9bfe3be2b1405e44781351d55af76031b5c4bd9a08d9a204b24038b0b92255723ea1e80541a591ac0ddb0390104c7b1795127591582014326167e65a6f0d2c91cf00fb74cd0eecf15171f9c8c37e99c64f024c5d3340e74d2c3a02baf54ce0802a4966c7dc2690b968e12bf6c0ef3d73112508d65f9dce7ccdc9d1462bb5bcb009cf1c84a9f950582b93ed1b2009263c9e835fbb2f55cd64e931aa16a13272580f4a4eadb9d452c8bd036629dac1d0d1c56008a015609c2ab53e2c983f00c5e4dd4713e7e448263805bb368580c8e6cf6d246d1005c124c85ec3f596e63690f23337f2daa6c500c6d21e4666fe5b54d8a01d95d745b47105781a873401ef35e1dbb2e587e26eb83b9596474e1e30b3c01ef35e1dbb2e586c16894b7e67ed714f13c9015ec8a0b335a77b95f80293f24d15cfc817e3772c08bfb6d919a7d6661fb670883e92d8befc03d0b2b7437c5f9df616729ae046849fa43f63f1b6e93a44279ff366d301a1814a68da366c9388dc026da5b62e6ddbb53878e06ec9ae3d88aa2e489d1738bff736e0b6281c62fe0bb08f9360fc10028ec4cfa0ccfebbaeb4d9fb200989a918a7662236f80352988d4d89885f9e92a981f5d0ae3a9d92bb511bc6a766773fece358e015ce9e1bbf0a2d5060283014180a0c0506028301417fbd110ff9b1a4ea2310acd0099d73ec58e17055d802e17ecec60456dc4c52947d900ab930582b5376703ba0d21dbeee4c70c02ae4c160ad4d5c0035c000540034c00038c8e0603896b546513bcb00945804035167a51075a580465993f7a5bd43609772c0c63b86a7f6427e1c1ea96013369a9306eb623b2872405fdaaa964e3270c34f8e06ce42220f79a44118b140727b040ee22cf11d7e0534a356ccb0c65b72e3240d5b25e9f49b406320b8e03fefe8f833c971d0f5b2406dcb2ac316d08f0868648053b289a3858cea68c31c08006680052800098000380004800028000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15518944552) (instOfNatNat (nat_lit 15518944552))) (@OfNat.ofNat Nat (nat_lit 15523654580) (instOfNatNat (nat_lit 15523654580))) (@OfNat.ofNat Nat (nat_lit 74946506804042627062746637610688944999096931156066129122189861898233029543416230850978529035880035009964637664180017749933440771312444757742444465329741664684330760920254651681173925063936800766515732809852070706560909267951369011818912631921753335812330335466372463143894878513492195750161542973159056341420738404077388425715029940526461250684596613253147605226152958499810185124256882060404305268548365575189214131617298358843729223254709634002548843970060902508778110394309484026644256477976938953705587379449799718978117309472913275805019993197266501348760074955089184633202560452607577884385445876456240321114272117149997018375399950803831650860826321250125614749339059579163686151152052749651562537982994899611235537988038617461354323202060212527909839636240032307644218926966662951888093438239869714608040193735088305435971816734521224534466708948758364131505540215142699469098703971905594734827537567597573643973589223510189952318571047028947465877177873287385936407023816728908325293725170069291997926830694757192056571877080211526362710578692771607148848373463729252309827917189899904797389734379508821259310588314318600455393441222089128883736577012624191035565249514110316812887591902428932573280312794896324194731764289376972495728868316853018355070609457231365257454656548062599200442699546147370043604300720750174386709131954291306453132009158771485643143063430292869662469100249239279344883754880297609310997698046551236523128591724629500493358492473960036261749370443059428918039517662742560922864827540957274820587657056762654916013545120299119110208735175685112303393256356271585068439618432589623086363249710194322799963965141203830649016756757846890956152740111800194328474020580876716908756018029072821922459798654585894722796824024366906708619518374253461775748733808395188624995958210129612600306267083917100674825516444707910478852882302247949369468925561834724512112022196439556308876124450234886654807108293463911155595271909933912244978597644948217039031685372624171935642910993117251122593116530775996577676788507005118795939785421966642239741276936449902627210229229617395396732474393633362598521275926048372746728260607289678267829069113313132720131098885876531908373542317300878411622647247530781040958984960791342605116446550167490615411518159491934507244861800960142964355749671521274084642923363063009048968285743200204369382667845650473229528127060355967606393365478208174843705427750787637864266678292939150209147027821724288768818749601439253429871388425507180106404691829771025175439831305156957273041827739660032804072550702928622161956379826388796785673721471819955628709555096703651725723513254857381312960673608751503817485232099098850912862013283389221476664624153994307908194501047979273339097883082755) (instOfNatNat (nat_lit 74946506804042627062746637610688944999096931156066129122189861898233029543416230850978529035880035009964637664180017749933440771312444757742444465329741664684330760920254651681173925063936800766515732809852070706560909267951369011818912631921753335812330335466372463143894878513492195750161542973159056341420738404077388425715029940526461250684596613253147605226152958499810185124256882060404305268548365575189214131617298358843729223254709634002548843970060902508778110394309484026644256477976938953705587379449799718978117309472913275805019993197266501348760074955089184633202560452607577884385445876456240321114272117149997018375399950803831650860826321250125614749339059579163686151152052749651562537982994899611235537988038617461354323202060212527909839636240032307644218926966662951888093438239869714608040193735088305435971816734521224534466708948758364131505540215142699469098703971905594734827537567597573643973589223510189952318571047028947465877177873287385936407023816728908325293725170069291997926830694757192056571877080211526362710578692771607148848373463729252309827917189899904797389734379508821259310588314318600455393441222089128883736577012624191035565249514110316812887591902428932573280312794896324194731764289376972495728868316853018355070609457231365257454656548062599200442699546147370043604300720750174386709131954291306453132009158771485643143063430292869662469100249239279344883754880297609310997698046551236523128591724629500493358492473960036261749370443059428918039517662742560922864827540957274820587657056762654916013545120299119110208735175685112303393256356271585068439618432589623086363249710194322799963965141203830649016756757846890956152740111800194328474020580876716908756018029072821922459798654585894722796824024366906708619518374253461775748733808395188624995958210129612600306267083917100674825516444707910478852882302247949369468925561834724512112022196439556308876124450234886654807108293463911155595271909933912244978597644948217039031685372624171935642910993117251122593116530775996577676788507005118795939785421966642239741276936449902627210229229617395396732474393633362598521275926048372746728260607289678267829069113313132720131098885876531908373542317300878411622647247530781040958984960791342605116446550167490615411518159491934507244861800960142964355749671521274084642923363063009048968285743200204369382667845650473229528127060355967606393365478208174843705427750787637864266678292939150209147027821724288768818749601439253429871388425507180106404691829771025175439831305156957273041827739660032804072550702928622161956379826388796785673721471819955628709555096703651725723513254857381312960673608751503817485232099098850912862013283389221476664624153994307908194501047979273339097883082755)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece433_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece433_q852_oai
