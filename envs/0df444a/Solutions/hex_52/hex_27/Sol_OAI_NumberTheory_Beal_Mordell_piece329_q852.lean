-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece329_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:44.166491+00:00
-- url     : https://prove2.me/submissions/4d11e463-7577-437f-b12e-9486237cf2c1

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
private theorem piece329_q852_oai : Chunk 11445624680 11447584788 :=
  certify 0x19913b0b7bd8bf1e07e00be7b694bc0e379dd3c703a6b037eb07bb9d7982056cdb9aedc940b5277a927e3e4053321960753e1be20de8c586bf03466dc3bf5d7e831d819a3bfa3789bcecc0303cc6f78c86b10c38600cd1ada9f01406135040c9e6577ad015f3bc86281141b94df8996d4c14dc9005a60af920edb485d818c14835d063aa2b3b0c0ebd1a82fd8cd88b4cd8e038f9751512d8ba94ae3240dcbbbe7a782c3e01506480068e640093069259b0c9036df383912a1dabb7a02935372982ae5bf415f2408f9f8ef1369361404e2809af718eadd752d9970f2c04776debd6f0df63286a481000dafffd4b12d852ab4373cf7671c0e7903ab8e8232de857e4806522461938fbbdebb8c902b955ce1873152168f99200d82b0673680a8c55b140ed4df8588ecea44cab64814f2dbe6ee652a10154501a62fca52e429cca8a6381d18cb3039ee701907f1c05feb42ab6e4c21373860594e353fed6bdd0c0247009fc2ab378903179df81f895a45ec1bdadcafc0ab2c052b5a6b1678608197ace00aaaf1ad16fc0a37c9b1adbdf9fcb562818cc5d3f3cd312debd02f0a7aa34f0d2fba80592066864f3e8184be6bb022038774466728077a01dd7079b26c19fcd5c3035e5ceedabe79a5b81b9774a400876bc516e12c0d2f61b547c5dd66062f3f5bc0e625ba40a8cb0385b428ecfba7c237a046c09d8b1ab911dbb032a6c74687e5d58f5f81661b0bb7c81d48fec1029a1530bf2a7426948203fa99e785db0c1552714084556966396f3e852a8e05a87e2ddd952dbe35c3037419991bcff4416558a07ab62e9948dca4cff1c70215655a256c1a4c634e380475f70ef67ac6b2a051c0d1e15d50dd2a78147a648173f3a4f112398adc040d861d28cde936b63a4815525d180f099c5e76c503066b1dcfef603d1cc192076f340c5dd436f2741b240c1522f581da48fc23629603272150a2ebbedc2eb92409c0e1a5e375bd99741b96019c940596cdd1a6424c702be63248b70918a148992067a423f1a29259daf534b01b2e43df05bade9dc42e5807b9a8d805dbda2b939c90155258e5bf7c349702d92079a4307afd9f11ac68b24040600bcca78f76fd0848207240ad733fddb23e002fc8f960167888861ea0b93c47b240d9ab4b76ac146b2e25e481ceba887464ef4e72b132c08f2780ebdd05a7c8538e055e190cb1733b1dae8bcb03da3aaf866530dc418204004dbfff4cb7ffe89b92a539e8f6cb00c47ac73a044f8540f992063c9e7ff615b5ea57cc70382a804d8f1331c0b82030427bcf4d2cba63f3c70340fadbec97b402dd81f2f97045fe8c4516fc0fe25f5a3b7d516047e04ddaedc0ba948225cf14002bc81cdbf023b9338604fd837c16c0a84923f1402347839873e91400b58e0654d833648e2dddfff3240fe73db1a88a219658b2481899debe1a2c564353ab2c0800a0800207ffec7ffe880002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11445624680) (instOfNatNat (nat_lit 11445624680))) (@OfNat.ofNat Nat (nat_lit 11447584788) (instOfNatNat (nat_lit 11447584788))) (@OfNat.ofNat Nat (nat_lit 751845314916173509613955527183461736979818805299594053539434000414822936224042122340348412370568739784302274305501561269479898000244862854812966858127980873817478612710230632816744685015946585962925145583723015030717023872170006308863111785870322682293000085678548947766477902150049890694621905723703427668612262471550437366677762993934172975122923692151912212907855032841501318521636435767799456372145021303233354385188505760906731801196456922582348547130489106782998622608282679009355620635518199244976344569103854080428060514557246289672931698347603413120682569846617848836870620510301426918322350748773277902200823684746955479098801134042242838133834080502663064839737156795668617024268213398050871925008832691176545076786731809200668801399907573788845640740370637198263244105507533269575235900437737238736463615726705336457391102652005642059398068137903583223081717994311180720559755360512089835337621279019721242499225308145261074036100092320650530367382565123549824099352198348286978984442569608633719107930970462057546928169310837251025984422959580993490390451886373411963324018062756843248528194724022030563811761159489742572891302046240501237816181271153834673873495875691070048758460161905506326751656280177998272404055062948986358115123087790514199801687511150085677996600004631595113451484624216967075208727574127837359435984894153154450332220354568261997824110778343750157397354873742049665572808969115648857244925749880829783488149285033619253328175640716029347629586852214134740156234741081788599362152132102813967655344548575887432616920582137309428788657907784595480468390368126309789415616929340654486598205258928946992235189592430212689590156279660094988875985666596960068247046156857537658272414644373994162638507919203896591904310387504348934283686778298287231909602602819263002496668430055540663395070787238320318773690710030507618329866587721935688816372881103978132638735228162867823878061785308466467907307168874597793753135324244290654424906206253807049387376041834294857076682809257183081763119856187750369667626877299545003138213905936656794451954996921529311422747486485023870080856290724572735269118973482007635514661889925773004164054349162702224010281161023843671212281059833665737683003839053025182092211122241664900683181120128935937627070854743402498091580744416873964466649254674000933274739384915088498016690852604076643954227228828669496758616387085070624229871375516279635672757013544237479911875999457613803654443135504626828341125572168084935580911304051007711655809597726066500084655114944514) (instOfNatNat (nat_lit 751845314916173509613955527183461736979818805299594053539434000414822936224042122340348412370568739784302274305501561269479898000244862854812966858127980873817478612710230632816744685015946585962925145583723015030717023872170006308863111785870322682293000085678548947766477902150049890694621905723703427668612262471550437366677762993934172975122923692151912212907855032841501318521636435767799456372145021303233354385188505760906731801196456922582348547130489106782998622608282679009355620635518199244976344569103854080428060514557246289672931698347603413120682569846617848836870620510301426918322350748773277902200823684746955479098801134042242838133834080502663064839737156795668617024268213398050871925008832691176545076786731809200668801399907573788845640740370637198263244105507533269575235900437737238736463615726705336457391102652005642059398068137903583223081717994311180720559755360512089835337621279019721242499225308145261074036100092320650530367382565123549824099352198348286978984442569608633719107930970462057546928169310837251025984422959580993490390451886373411963324018062756843248528194724022030563811761159489742572891302046240501237816181271153834673873495875691070048758460161905506326751656280177998272404055062948986358115123087790514199801687511150085677996600004631595113451484624216967075208727574127837359435984894153154450332220354568261997824110778343750157397354873742049665572808969115648857244925749880829783488149285033619253328175640716029347629586852214134740156234741081788599362152132102813967655344548575887432616920582137309428788657907784595480468390368126309789415616929340654486598205258928946992235189592430212689590156279660094988875985666596960068247046156857537658272414644373994162638507919203896591904310387504348934283686778298287231909602602819263002496668430055540663395070787238320318773690710030507618329866587721935688816372881103978132638735228162867823878061785308466467907307168874597793753135324244290654424906206253807049387376041834294857076682809257183081763119856187750369667626877299545003138213905936656794451954996921529311422747486485023870080856290724572735269118973482007635514661889925773004164054349162702224010281161023843671212281059833665737683003839053025182092211122241664900683181120128935937627070854743402498091580744416873964466649254674000933274739384915088498016690852604076643954227228828669496758616387085070624229871375516279635672757013544237479911875999457613803654443135504626828341125572168084935580911304051007711655809597726066500084655114944514)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece329_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece329_q852_oai
