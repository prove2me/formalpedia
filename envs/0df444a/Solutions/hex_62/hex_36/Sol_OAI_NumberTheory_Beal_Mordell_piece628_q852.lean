-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece628_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:00.517483+00:00
-- url     : https://prove2.me/submissions/276490b5-3469-4527-bb2f-ce87442c7f51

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
private theorem piece628_q852_oai : Chunk 34069543289 34093931592 :=
  certify 0x3b508367534e4f84b551c0370d3709d904895760400013fffd5d8127911eceeba65247027011c423763107e93692071d31a130225416b34c7038dd3d5d2e41a807a78a01362c5e843dccded7f140e668deaf423ff795b8604539a3f773ef04c3b03ca478f960b745bacadc9a0636b5846f301fec2f28934033cc06bc2d55301047d960628d4c449ee879d98004b008f9966c20d3801b80c180c48bf162e9c8fc0feea4fb9b941a89de8188c54c780dffe00bd002acbe294a9b20772040014bfffce67c61c8e2b845acb040e52f4a13190ae9d0118e0733e56cb52c8b8e4f403ba3820f2e0d483508da681938322bd1bd63983c100fccc4a9a3234ee7382018b8afb83ef3246e408fec157fb3363f697e0400153fffce767346f772e8e8b8b1cb030ee14cae28664b0dbc89a0549f97d1cf2c4214cd34b00d5d9a9b8fb4bc3c7a05e7dffa2d0235826f40d53b09793a8801bcd72481966a2d963374ea7dec4901e13d44f9aaaea46e2181895bb3539ed91f48ac50335ee67370ba724d52180630eaba0b85445f890c022a211dda8be6582386011c93844f06384303f03e737afe6dae3a17201bc5ac0a900ad528811408c02d945d6845ad1e0806232c74b24bb8ba64100d58bd96c09b63ae9f8100056ffff063d8cb55f9875caec0ac7a44a319c2b11bef8e06c06333de40cea2563140dca8c52a8bf4cb1f60803cb5123c63c34b258c50114f802d18cff3a44e18161cf9259e6e41d579450091f668c0a0aa3bb748a0400163fffb8fcaab4f6ab8c56cb347020b7d8341a981b7862180598526049206b52aa44900bb93fdaf47ed20492180c8e33337f11c260241030d4f3589850795c7a05da63623d8a0193a97140d13bba829b9dab81e81ea42c8e31fc387aec0e27015fa9773a6812081a57496fbf6b7b36930c0df388c754e08f2cec8601973adc3ab34a70004300e4152df5cb27801d812c9bada0f1679100011c0277695928025f8be8764806e6309915bbd95f8a4501cbb909ace0f3fdc098a0400173fffb855504e22c21f104cc3002dc54511c98f225021819579bfb69bf96e2190c03ad85ddad86a3aee8bb96040017bfffb63266c82bf6edddf4a1240c52d8f13d5b1f9f60d09606b380555f2b62527e1140111a1fc10eaac34ef58e01d66aaf944c163a09b92403949fe44f99c0dfca8601ca619fca2c099c9dc300f754eeb7a05db0f208a028d85d9a5c89fe78034701c98e126767fb3cc832381d520439150c56824e450018eaaf97c3ccf2d1218072e88af0b02f7d548672c0cd7f865eb00d8cafd88e06ad5cd12507a78bd1fc70138fd7802c2f1c8dd88a001caa9abf5ac69993132400153a5bc94ea1a5e07c960174c1d3f069d39fdf47240f93746e00f385397e78e076aa833272838fd4b4303d2c29b154279b81722381d11c367fdc4e0283cf52c0800317fff5cffed3d755f25b5f8179601a84e073238e8c53943034cec40119e3430f43e38170a19c92f204cc148d1c073e43824ee349d3368601c463bf255b82c573040d0ea077c821bfeaf35e480405a0b14687dadb6eb52c0dfd1c6c7487141e6a60e68100067000025e86098b1932eed97292c08e4328036e3ff3ba61496050c034f23e3efc7db84700416b5a6a6f15bca8820038c662400015aeb4af24080036800147fff97ffee80003800018000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34069543289) (instOfNatNat (nat_lit 34069543289))) (@OfNat.ofNat Nat (nat_lit 34093931592) (instOfNatNat (nat_lit 34093931592))) (@OfNat.ofNat Nat (nat_lit 8453547700351808240887564511852739069389579056798422016076350197598820495595137816828990005497393183287906492763723560490219881951344774604243768441481363210500195006128508217846129315428230592076697836761378552743206299094026603304574938386896701014602376076065953240860809922296679708956137119200559466314925465955863776384756675710586141102577243313434849098510663240698454787791013080338436322742711204748716844552884016208229583025692618442788126083450009043960795057722212088151104150023690528982516215725877393924830355672315450607870479281121969769585716121596271536639408721538134031138036845413871033950767250774979250641161916116547485646442662547871933827924090829872397873544277679749076418477065472377133755960039479749176063789809867070601001464408279101168348027817559324118372319107231897339827584670017032077450670610481438878544661709234758397051001552897402748088483746963779169800044252297466861468977054985831682834073442106567336267949305671730535753431220977624919509442725008057371778920835197679180108424940127061668263015304643901364721395539079365409152421781799075101557635060370153369491974911477561004083921804002759146633836409991293137757001890540855187672911170689548037470223399202500510293441541268738858782274580625593257715550681099513835182032773541247407829467400628600343506935484477100144226515540031972304628454309461134647140642257336845256161748051192716851773951605343890862891951527402250026131020684905716586737225075731704218839823165721822521721440300020715887875837999104097720833392446311544855533996884935695921255467494661114726978655989098723065921952655394864872488478110594313202926773541944392658717215457790871339383619917476240675134988207054509082268530852262215454167665775428598884924360694105302698122743353657141546191595182821413027816407967523346342332334827455591239294460734792306907977570598792893170802150131523723936077762278775589770708208004598750444984848128700236735972637561309357469642289622650232325709393459694677659532362206965048211974884548469089709163284611255329873257217769920641479011506108373949944300562519948024644960150479429555064340243013382235041131335580577025804851701521820713487031473209965132132289190401415499461145446968785733581973502829026359054171677536753209013502566924308701635895425293904398869969082599544517126032796887075350008394896003463265753104254093242410853065355129317490853153858047253731709013265713436803578612533207184764370743066654151494436701442364512477963079175375999382596561977425325513303843858885696266185083421490835975339259557664899923149621860432351752258315758263832066179262538815025195826801438399821599811803344523613050026802188180358921135095089820412199568393887753955304726479710337021683270579289204659080330850162420663329404824122655110531728877194820646967527495586677768845674396902000177113948215349933449077335848748713783901649179840655498265833072265206956040) (instOfNatNat (nat_lit 8453547700351808240887564511852739069389579056798422016076350197598820495595137816828990005497393183287906492763723560490219881951344774604243768441481363210500195006128508217846129315428230592076697836761378552743206299094026603304574938386896701014602376076065953240860809922296679708956137119200559466314925465955863776384756675710586141102577243313434849098510663240698454787791013080338436322742711204748716844552884016208229583025692618442788126083450009043960795057722212088151104150023690528982516215725877393924830355672315450607870479281121969769585716121596271536639408721538134031138036845413871033950767250774979250641161916116547485646442662547871933827924090829872397873544277679749076418477065472377133755960039479749176063789809867070601001464408279101168348027817559324118372319107231897339827584670017032077450670610481438878544661709234758397051001552897402748088483746963779169800044252297466861468977054985831682834073442106567336267949305671730535753431220977624919509442725008057371778920835197679180108424940127061668263015304643901364721395539079365409152421781799075101557635060370153369491974911477561004083921804002759146633836409991293137757001890540855187672911170689548037470223399202500510293441541268738858782274580625593257715550681099513835182032773541247407829467400628600343506935484477100144226515540031972304628454309461134647140642257336845256161748051192716851773951605343890862891951527402250026131020684905716586737225075731704218839823165721822521721440300020715887875837999104097720833392446311544855533996884935695921255467494661114726978655989098723065921952655394864872488478110594313202926773541944392658717215457790871339383619917476240675134988207054509082268530852262215454167665775428598884924360694105302698122743353657141546191595182821413027816407967523346342332334827455591239294460734792306907977570598792893170802150131523723936077762278775589770708208004598750444984848128700236735972637561309357469642289622650232325709393459694677659532362206965048211974884548469089709163284611255329873257217769920641479011506108373949944300562519948024644960150479429555064340243013382235041131335580577025804851701521820713487031473209965132132289190401415499461145446968785733581973502829026359054171677536753209013502566924308701635895425293904398869969082599544517126032796887075350008394896003463265753104254093242410853065355129317490853153858047253731709013265713436803578612533207184764370743066654151494436701442364512477963079175375999382596561977425325513303843858885696266185083421490835975339259557664899923149621860432351752258315758263832066179262538815025195826801438399821599811803344523613050026802188180358921135095089820412199568393887753955304726479710337021683270579289204659080330850162420663329404824122655110531728877194820646967527495586677768845674396902000177113948215349933449077335848748713783901649179840655498265833072265206956040)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece628_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece628_q852_oai
