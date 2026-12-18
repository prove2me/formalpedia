-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece461_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:41:21.459706+00:00
-- url     : https://prove2.me/submissions/c7df95ca-f2be-4260-845a-db5fa7454634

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
private theorem piece461_q852_oai : Chunk 19115561480 19120189664 :=
  certify 0x13a1e246afff5c7b191a480bc6844cffe04d086891c0f22c4f674c75bd387e07806bdd525720ec924303597c470e750cfa458201be222a2bcbb1d1a6847034ecee605b901ec2fe349a003f7939fdee11045d7de4f00ec2c6965228271b783655ebb57621ed414614d0061367f45194ebbc3e1801edb955c6a9aa0857e4cd101ff1977471be576aa0c050602830141810009d00004a15f72c944bf9de07332c0ae511deaa68f9bb079e481aa78895bea73c00524502139ce0f0d94c067028a04cee1e739cca267af405d4568dd88c517c57e06e4c42d08f5923eb30400b0aadc550ecc33741196070ea5dbf096ecd06f400383e41bc675841d1fd96a606730ea85ea747ad3b052a0f5db456a273b7179e06140bf17fb3f3824e71405f898c0565e2bf8de806abc16fd86ace094020df55c01804b10df1c9c5a720a430fc2654ccdba0af2c020b06800109467c6bfd55e631cd819f0c00cf19e4a44a694257e0136d2715c621a47c9b140e1ec8d8a8f6858684db49c57188691f26c5002e710097db516c0027c0000d090ee6486c0692b159240579b97d6a7ac5f0043e481434d7650ef24ed70e112c08340eca98b1d163dbcb9603f2e51f33c50993d494701bb5fcd2af82f362c282581b8f72d17c7bb1d8224501d9111a8d73e539e6c992063669135abc23409c4300c8e8a4969d30ee4d163810ed38ce978da1faea45024c0288ae8b8d6f91f80699eb54456a62d7b3c500ec880ba609a1ae9a6180baed4807e5f7854f10c0f472b646a7ce0b29e08091c8ed1dfa21970ec0d82b42d95c5facb17e024a728a53e3bc2655812409a39fb14495d865b978e012c3356c72ebc31ef40dd613554c970d951b324819b0ca539b5f19c8ec08d8f2f491cb2f25f3ba4811c846a33ddbc70dc0606013bd79bb8f451bee3f22751d88f2ddb106660dcb2c81855803b0c03c1638f9b0f19033c456d6180779a01376e83fc6fa85c565a733540d631397b162da1a786ca7e499eded85e0410050944d07d38a7affa890a20150cbbe7c315032eaef81f99ae5858c4fa63804131231cd2c2ce33d00d917b5a4e4997df9caf2781b08de65ba2aff6d090c0069f9fd1a0b999c5479472a805836447ad6771c8ebf3fc49c6a34b6c61da9ce54ae06ef6ed58e8d8b39dd328c8b5fe478f26d8e04072badaf81cc2a9bf0082d77fe5e1cc67202b1b2aa02797354d68387936ece0dee031d5cc704fd746780376f106793febb1305b13babe84e9720b626806c648e3122d6f31cf4950459036be91637ed59fe1d7e3c4dc67f5726d7626f413c0ed092587654e1870dba47664b25f8577c100b02883789b316617a0050e9dbd1e68f46951ced4400dc31564b9d4665d11772e7205544eee409c91d57735252538e32c3dde055de64502cb8b6f2c22e0ec47a0010200b9cd9be8e40d093409666f7ec82455b8881d649b12b25a4a4300a40f64675c51710588d922d8baf9364579a570031398f63cb3051b7bcccfe9e1c860013a00002aa9bbe27fc238b5b35658094b9037836b93a340c50375533a8e555e4ea9f8183a2ab59975b6728af1c08004d80015800047ffff80003800018000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19115561480) (instOfNatNat (nat_lit 19115561480))) (@OfNat.ofNat Nat (nat_lit 19120189664) (instOfNatNat (nat_lit 19120189664))) (@OfNat.ofNat Nat (nat_lit 50948670391428241249441417511129214478612002391904231681273562850017994453274298546220937279201151642389538703020613325665672468686337206190720146226212877083062221496103094296612732522247399206808183242465516522351263420533924797217095002337579754595596923123160072165425349938388136229961685814131162832037750833072326236018452285992991488295856108748297192442003741895417992772176812177969169354234167831937282704446022416870663850028175540412554428618479157601998117282926298802070325334765698267735123290561719008628796483269231812628337646881573698774005926734612634143485371273395391954427769470681680056056102836957943075324496900449227976616317924222586728578380733943264195364388700943887942783430002977936068695703300454648240118602264123043677984225756005320288819032128718436505384259686675258368127508022441359291231949581784412508255230211712156496554565765001075734893213807693078537037714124155283992339964853964742660215372312943885280998318172464092206614540806633175090789999628929951620687618826960015638912790961423880493810760134980605774251391996907170019905276544650820187664305046670479924933487787819841285198846045228805692389096373434741340695432803651537722040682823302304473048555508397410579440283629265736177312427442503803477278731166032422327427402626425603940922173296867184660783628210557043071692975294038247680837896041550843410108579811171805228244311586791928247568337233284854897021728092887571812126290997940125677862369330738611456355585725195142675324067366488138348757386658180496415069035150410458913200407535255461410872418488550014268544564534880836746524701625940117289586551540319757841696545735233422745634737381896406357967175941248100260977560697825993328960274849576761559418538555628770128277177307776641281794298259146041306650831222058571180766510647293049359686706954375170421985107980246338361650736976830920061337422309969816343842272279132366146000902367057970048438770847693549289902384971958155953950548508967628030486431094571837010915203512316365550337912215400259452767057292315566062588248918330787001024262488395680845474902863216620905535461531729766161607015952324783312682369121990634228220422310847989133721098128585070927553848939560500791068104743712055759497641417266131384774968505989357663420895506312301968395914099565154550495399133155184308845643498780138451058357003412999256405512194918886251183759156578487577087001985727015835810400422346228573193221643010318460836000386342239424608494051846424375209005170370068059967896256006102980157049975900927446354902947818364676302836682433923341428240181347835540988904499242457540597920078136888244163275343257251632510797971485025715369176968636863769567221185232596689383137152877060869719821916524804248860175493205852164) (instOfNatNat (nat_lit 50948670391428241249441417511129214478612002391904231681273562850017994453274298546220937279201151642389538703020613325665672468686337206190720146226212877083062221496103094296612732522247399206808183242465516522351263420533924797217095002337579754595596923123160072165425349938388136229961685814131162832037750833072326236018452285992991488295856108748297192442003741895417992772176812177969169354234167831937282704446022416870663850028175540412554428618479157601998117282926298802070325334765698267735123290561719008628796483269231812628337646881573698774005926734612634143485371273395391954427769470681680056056102836957943075324496900449227976616317924222586728578380733943264195364388700943887942783430002977936068695703300454648240118602264123043677984225756005320288819032128718436505384259686675258368127508022441359291231949581784412508255230211712156496554565765001075734893213807693078537037714124155283992339964853964742660215372312943885280998318172464092206614540806633175090789999628929951620687618826960015638912790961423880493810760134980605774251391996907170019905276544650820187664305046670479924933487787819841285198846045228805692389096373434741340695432803651537722040682823302304473048555508397410579440283629265736177312427442503803477278731166032422327427402626425603940922173296867184660783628210557043071692975294038247680837896041550843410108579811171805228244311586791928247568337233284854897021728092887571812126290997940125677862369330738611456355585725195142675324067366488138348757386658180496415069035150410458913200407535255461410872418488550014268544564534880836746524701625940117289586551540319757841696545735233422745634737381896406357967175941248100260977560697825993328960274849576761559418538555628770128277177307776641281794298259146041306650831222058571180766510647293049359686706954375170421985107980246338361650736976830920061337422309969816343842272279132366146000902367057970048438770847693549289902384971958155953950548508967628030486431094571837010915203512316365550337912215400259452767057292315566062588248918330787001024262488395680845474902863216620905535461531729766161607015952324783312682369121990634228220422310847989133721098128585070927553848939560500791068104743712055759497641417266131384774968505989357663420895506312301968395914099565154550495399133155184308845643498780138451058357003412999256405512194918886251183759156578487577087001985727015835810400422346228573193221643010318460836000386342239424608494051846424375209005170370068059967896256006102980157049975900927446354902947818364676302836682433923341428240181347835540988904499242457540597920078136888244163275343257251632510797971485025715369176968636863769567221185232596689383137152877060869719821916524804248860175493205852164)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece461_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece461_q852_oai
