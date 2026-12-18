-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece499_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:29.118911+00:00
-- url     : https://prove2.me/submissions/123b9298-bb11-4071-8d46-5e5747d3b69a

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
private theorem piece499_q852_oai : Chunk 22723661764 22730879348 :=
  certify 0x8e1444843e5e49e3645334036f920f74592ec806081a1cb48345033d01efc0a205d24535c151ade81a1389f27e69c6509f4c903ba3753223e9896a01fe2f5510aee03b7014c1f910168e0afa5b56581ef9db836d95bb7b2131c0d31cbeac42dfb7e5e807a7e385ba5b27c881dc90245aeaf4a9d4896a029d57f452ad21bfbb0376a5e343c1bfdb7200efe48d761d954a063140848fc90ed37a1caf1628088502c43ba96688d57dc1a4a0c898392a9bd031aa227675df1d73e18a00ba876e414e8aff2c077f27640c0fe0fb383c3dd5c7f19ff3a7d562025fef0c0ee191d64f40d6813e69910caf6737c0bc500e7e2035c42f559013f9204c1d6acbaaf51aee3f26895099ed4869f941eb1b3b6067a541ec2566fccbafc7fc8931d8f4296a060fdbc58719bdb4b0cc7020006e0000e0010e0000fae3797a111d81af6618132069ce3d4572d461872c06b6e09f44ea2bdddee89604095b2e3df375f995bb24085a51f0b04e3a5c5e8150339980f1d79a7c871c0877529541b8854fefd8e03ec7fcb4385b84614c300dc4e44df076981c06180f1a73e34349ff461c31c01ecabac90518459e6080f3734b0d8082827d4100f2df92d01c2a70cfb8a045231a3a552349c1cc300433b84e96e4f79478203d921a82c72586d53f02e71c03cc7c581f62a49203783796dc3760a44bf00fdc8c00f391c3e45ace5814fe734e2ea486d6bd033eef92c6a6230c57a01866f7b5f3296268f402f7618483b79077160819d6a2cd4e0079380971c021e3a1e7e4a72c5c807257a1f669b0741ed45002cb900f91eb44229826acaa01f194d7a2ceb2fdbafbe8e3c1b8ab8a46f648a073f9bb60d7c738ae403facb5b935e97a6a7612ddac804d7559fb501fccdbd3c1befc010c865ef18e480fbc08c0b1ae09846fc016960e27ea392a9123248198b12d6b02bc62e541006d82ed6679410824aa93a9813db27ba313d40b4ecfbb25b92f8e1618c8009a06d9b8194f08b77103f0078278dd90ecd7b1e6089c2b805d9a0fbdf7fcacbd0c31d6733e96689c548e06959326b0048ccae4044280dcb1a362deab2cb8a5ed5d39d7b7119ca0804542442fdfa49a4ea270455c01e1a1d657d27dda730cabe3f2d9c65d6e1b1c02d9855de7c845d792858bc8b602f93a7de3a42aff081c252f678fcf4b2a38063f46e6f62b95c53d03b62c9d112e477fb778a06243a8e16184c7b70059b0f94eb11ee6d9dfe58185690d23a46decb680043800028004380002adaa889f6bc0c6e549f9600205334e1020040c49c70390dd1e0ce66071cf9765806292880f69a1125196c903c1cb2d1689b282749e380f58bb9a2875581cfc103d7adc47dca9fddc121920439fff2b4c24ded4031b004c161a520af3d8e006e84ec563dd9cdc031403f25c0ce67d69e531d8e02fce461bf53db5994ac703242c5c9d9cf48dc10638061838afc5eedb55efc0fba57e7d42f0f555e0810900fe8a87f8e4fdc10038b864334241afbb18a038df5a1e2b0fd3b9ef140886e970fb8cb33e2186067eddf96a6de577af40309028df6c7009f86080831e4d329c3507c9c10220b4a3dd596a89720794ce6d3210541e4bf0309b3d9722a101a97a02587138e1a963dd904b240b80275eb9678899172e48014c1e1c93a5ceadc0db47651e68e9d1c35039600b1c2a3d89ab6d5ca572407d8ef5cd76ef7445e8042c4feaa12e484b9c10006246a53a5bcd98011a30d65e50719f05ec9006f38d6d233a8bd77a051a22d15e60e3cdbb007b4ee2a6ee732d828edc6980232178d03376dd6ebf8004280013800098000380002800008000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22723661764) (instOfNatNat (nat_lit 22723661764))) (@OfNat.ofNat Nat (nat_lit 22730879348) (instOfNatNat (nat_lit 22730879348))) (@OfNat.ofNat Nat (nat_lit 7319565782667083872177206555309390472829129660100563823710763327106574885768496940647934809712923230341974332033819797719881299055146322368780696847247000147102386431764387985188633623599364794777576743829514974449655661832648157026739124149743864079331920855536831252780456515802233851946841340056925609203725015159097588480274536320372612991997264032361063391968355885352838002236889651981081828710901208140846027386602557557544105427708930549237368488956655879870972679154363179152319715535143641177012201927445376524699699653215815334892132883416193864975218591876449401277997752746198731093668307614007398393254615304599267834182311985416419482196916225315368341172508044027698394267530402979638077427382957001783036932420256078868415415883968940416015773657938203517444230762959806773061563322502341006496705558003901434778488107812495834190034988853820427633710591949802300072996774487697097867830052423702050418815200599022475655455819699191918232421183500872912479579073810483530586104912731578812850661124424868836020211671224003981222862582754715786391501893639497850863147007839142366925201642375419364072765478066075296869479098269012888668347830346062316928687076448095500231518858056496207824721647195396913033201355726142329825716784828946154890137681883031425232380787125083433897105801998339366915016576698298544705947351488254182592286208036058518344390334696289338173072528882458430014231320747148184237267851956948083955879319452379010254940607169547254104629713858747252829125609640716067297543447595259309529445777207219478120122157093173985751217162975984832785077596222545299475196756851361636372042358322751047701588538687551401891635467736320862002530986499404147119557536703668359781841171587116846877509013894750377408189723782794872304103178762759048739255660684439003256926039239737056445700610199489408790718878237994606900517442078884680743531870340817555039131282276707231420509300201937593952318993049788958319619654617326959654369902223762969848465167300336647364827377417083715492667741485227176533388676836168933394157570263805188961004343494461165417955965403483763322922216152836627332580179159009444484278057955072537654143916577116112219759523553964082489913391531430577813409314149558029537708968251833619954920437238963907988838274961107555043242365144194910806026477063002410549311340447004104815047062098462225709155029497179408115931282236067787145187597546349324106139933609794084873074506946185056234303573376104168570016364135513117340300911329575549996316395865922745686597268956908855902619152987934231779394755610625527158825413335983268140585715638561017185799130816716354253822069864733506221460859437022724663726576882114385809455802481339835119424688426808453920681494154726031657462283175940021095945336730053271973527789580056557016469957524652436964582000465912695102395057108012065908451527246361224416809062886527221760714353692167592128104956008690515053525828040270439480198901139854317595871537703801075245949051215700503112747210572534877502014589924635542711008519185995669469185080765416853808514870858064576378660221731961265861010926410384905273790849464783077381) (instOfNatNat (nat_lit 7319565782667083872177206555309390472829129660100563823710763327106574885768496940647934809712923230341974332033819797719881299055146322368780696847247000147102386431764387985188633623599364794777576743829514974449655661832648157026739124149743864079331920855536831252780456515802233851946841340056925609203725015159097588480274536320372612991997264032361063391968355885352838002236889651981081828710901208140846027386602557557544105427708930549237368488956655879870972679154363179152319715535143641177012201927445376524699699653215815334892132883416193864975218591876449401277997752746198731093668307614007398393254615304599267834182311985416419482196916225315368341172508044027698394267530402979638077427382957001783036932420256078868415415883968940416015773657938203517444230762959806773061563322502341006496705558003901434778488107812495834190034988853820427633710591949802300072996774487697097867830052423702050418815200599022475655455819699191918232421183500872912479579073810483530586104912731578812850661124424868836020211671224003981222862582754715786391501893639497850863147007839142366925201642375419364072765478066075296869479098269012888668347830346062316928687076448095500231518858056496207824721647195396913033201355726142329825716784828946154890137681883031425232380787125083433897105801998339366915016576698298544705947351488254182592286208036058518344390334696289338173072528882458430014231320747148184237267851956948083955879319452379010254940607169547254104629713858747252829125609640716067297543447595259309529445777207219478120122157093173985751217162975984832785077596222545299475196756851361636372042358322751047701588538687551401891635467736320862002530986499404147119557536703668359781841171587116846877509013894750377408189723782794872304103178762759048739255660684439003256926039239737056445700610199489408790718878237994606900517442078884680743531870340817555039131282276707231420509300201937593952318993049788958319619654617326959654369902223762969848465167300336647364827377417083715492667741485227176533388676836168933394157570263805188961004343494461165417955965403483763322922216152836627332580179159009444484278057955072537654143916577116112219759523553964082489913391531430577813409314149558029537708968251833619954920437238963907988838274961107555043242365144194910806026477063002410549311340447004104815047062098462225709155029497179408115931282236067787145187597546349324106139933609794084873074506946185056234303573376104168570016364135513117340300911329575549996316395865922745686597268956908855902619152987934231779394755610625527158825413335983268140585715638561017185799130816716354253822069864733506221460859437022724663726576882114385809455802481339835119424688426808453920681494154726031657462283175940021095945336730053271973527789580056557016469957524652436964582000465912695102395057108012065908451527246361224416809062886527221760714353692167592128104956008690515053525828040270439480198901139854317595871537703801075245949051215700503112747210572534877502014589924635542711008519185995669469185080765416853808514870858064576378660221731961265861010926410384905273790849464783077381)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece499_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece499_q852_oai
