-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece782_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:52:29.189471+00:00
-- url     : https://prove2.me/submissions/88bc144c-3a58-4d5b-8db7-ed8e7e651b51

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
private theorem piece782_q852_oai : Chunk 53735013856 53785464524 :=
  certify 0x1440a61ce9eba4df48824806522caf5e368a05284500fdfa80770e490c8ee1807b97ed031c14f308fc0800228000ac82a9e0a7018fa9ed78e01bb3322a2af52ce60947016f494a93795448c8820456fc740ec0887dd9d4700cac3868ebdbe11f7820400124000424529c864d9369da403d3404ffa276982914baf30796007969e5a2a52fdcd6c44b006d7b1962dd2e2f7528a0673b82c1d3634c53dac7018e6b6d11b09b41c521805288397ef2f280ad1ec900268db020dc78d7782238072f02ba1e6b8405b711c00b1ce905a61c1ca1a0804f36ce0f86e42f6090c03e87b48a52af8d4068601ee07bacce4b08db3f03baf5744be09ce474f9e5803d22711853aff839020008e0001bbe1755cc45e88632363806ca774a5207bfaba251c0800218000524593b373ce8f60f5a280b6fb802aba4db4e2a24900b3598568b364ee2f3ee5807f5729b36b4189a8dbc901421ac5bed2dd5e7ab8a06273c565a05e3761c31403572371a9decbfe4a080688c3ce43e7744b903216fceb6eb12a4b8a66581b21a57f1189c95474f1c08001f800032ccf59732ef1917c72a66809bcbc369cc6c72c479d2c0fa715d1230a10932bf8e020ea95063d5ca7b068c7003d2f4cd6d533ea9b82029351d2df34f853e1040163f1a2b772f0499e802e86d5b4a15386dc08001e800013726c8197d48650817e9600b450b7f6e8c3954ae470345a4f3455b39a549f806019d8fb08111ad2410200071ffffd780c4e462e0dc98a286581cc59b286ead67896dd1c06f2ba6c230762b5cfe2807e1d6642537bf24524500fae702a6598300fe8204000d3ffff61fa307f83158f37ff513407be794035e166f8c022960248492fcde11184dc792401515254e233345c3c8e48040c347dfb1aee9c77749009a55bb898643b20c08a03bb870899bd654425f140ac3dd969668a8e2488600effcdeb2e70fab444300004346f7f9e70069f81a82c647b0343c60d4103c86a1c3773bc5d6736258100032ffff82996e04a895eca5f0c5020005dfffe985bd13a669bedf2be8e581b1fda55f989aa2197892c02266db12d2b53d93c8600f7f85d99a004f22c9140308ade00574b6c6fe860727894ce28a0f0d704300886178ee56a9b2720653601e85d0274bda6d5340800167fff9a30f88caee2f2b8cc3a96073f2f3db9b94631b42c702a21b87724c1e6f6fd8a0097d11d7a145d4093c303167a00e965a7de2ba18188d964a691a03419c10200055fffdc4292f06c7155bf483a3805db63c13e92c5c38bb1c0800148000a8000a7fffc80009800078000f8000d (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 53735013856) (instOfNatNat (nat_lit 53735013856))) (@OfNat.ofNat Nat (nat_lit 53785464524) (instOfNatNat (nat_lit 53785464524))) (@OfNat.ofNat Nat (nat_lit 250315073728334627134654252979940257206014352424016432045498263591845325337566881118017149043060973969561198294830610395382008590847561567724059963197369320544612030367062294016101794776665430513005954108884592019139886361225902708426862587974895187200499052749742306713053522347954360401447134354322890534659581783183217880028042261289811038401016262518245976600044945868389167003321766201262245681287479122047948786290599892349843758498588194033285556897948855440226023579915282726994219270963029845407563329246069251399846052173286645462549048909030402975644045627486502905309053099500644514129354048642267759393197712477202085606422143634923696040594797683291175828850130718814910739631050235443802126285815146609949780999153550171196691423823449866676519839224645745707788396130251644434404691044736135692090259814575426911390879217913067931569691270578610801618801954297580015726782804030235294160744066061266394819868084764026166989049178554970006265681778082326987713366550666141472980257490075459650634376070570636970377479303094445960270294616537372048191557091219802841905431238457631914873293936147685398261910927536890610652477226966074828341666834894667891480805976314931088217495885238983227093211901278022984974870492275886607679689815831394316693879508060291017603448544752162321036126712173138957312876500052116550220673796935984928322865002805821339010685135512612594531647300460742918868754738505453176057260690959324228823802149281625486356824394084150873105071348566612931039172173283995654593728984697112750272679190290478299112440086658758134441230621749725096378611669969591218047252952088550824400662216022633754352027604208381246209228934110729630375357131077153377297799086897830259853702225090224515054436130994135928469292100153274067368423755013973594764598034851536648899620985049119152206362217117471988714315804923452067992065303489225364186655656753358582406383795901682775155176267828905454113540367405900541931686604671317002765074342479260685863291155973072098666052414825717831280756566217239809748986982716258148434576283200831029668213761101061203083021105473025163001010242932586605486395866041842031538294270240102288003729812909054144547839745290471298182727596299193995515774964797931135586063847104446477) (instOfNatNat (nat_lit 250315073728334627134654252979940257206014352424016432045498263591845325337566881118017149043060973969561198294830610395382008590847561567724059963197369320544612030367062294016101794776665430513005954108884592019139886361225902708426862587974895187200499052749742306713053522347954360401447134354322890534659581783183217880028042261289811038401016262518245976600044945868389167003321766201262245681287479122047948786290599892349843758498588194033285556897948855440226023579915282726994219270963029845407563329246069251399846052173286645462549048909030402975644045627486502905309053099500644514129354048642267759393197712477202085606422143634923696040594797683291175828850130718814910739631050235443802126285815146609949780999153550171196691423823449866676519839224645745707788396130251644434404691044736135692090259814575426911390879217913067931569691270578610801618801954297580015726782804030235294160744066061266394819868084764026166989049178554970006265681778082326987713366550666141472980257490075459650634376070570636970377479303094445960270294616537372048191557091219802841905431238457631914873293936147685398261910927536890610652477226966074828341666834894667891480805976314931088217495885238983227093211901278022984974870492275886607679689815831394316693879508060291017603448544752162321036126712173138957312876500052116550220673796935984928322865002805821339010685135512612594531647300460742918868754738505453176057260690959324228823802149281625486356824394084150873105071348566612931039172173283995654593728984697112750272679190290478299112440086658758134441230621749725096378611669969591218047252952088550824400662216022633754352027604208381246209228934110729630375357131077153377297799086897830259853702225090224515054436130994135928469292100153274067368423755013973594764598034851536648899620985049119152206362217117471988714315804923452067992065303489225364186655656753358582406383795901682775155176267828905454113540367405900541931686604671317002765074342479260685863291155973072098666052414825717831280756566217239809748986982716258148434576283200831029668213761101061203083021105473025163001010242932586605486395866041842031538294270240102288003729812909054144547839745290471298182727596299193995515774964797931135586063847104446477)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece782_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece782_q852_oai
