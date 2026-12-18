-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece512_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:08.585872+00:00
-- url     : https://prove2.me/submissions/5069c972-4729-4505-92ab-30800c239d43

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
private theorem piece512_q852_oai : Chunk 22876375624 22881766492 :=
  certify 0x3594c79b2f5ee1cd21f1c04aa2cb8e9597dbb7607d5bc2b0ea334af8c8470378ab06afc11077b9d638075568f495b9fbb503f017fd1e56c2a92402380e90e4bdc7624c2aec0026c3a93142789f64b8e01a7070b12b6e538af400bec1fe12be4a41e6628037fe9056c1c8c72a5f277d503538aec78e70577f0002700010784078032bfc4f19a6f2c0c12c854328cf9784c6f9602b1297bdb76e6682f40213d1125601fa852458e01942ccc5b075f1a17dc703d8251f80801f218798a00e44edf5639fc483ef140324acc92c7f3724bf6281204713e0bf74c03fc1011ecb306d729f476b8202c19163b00d2deae40312c8ffd09dcbc816080f6f6062d8bc04edafc08b96ccf6929628237e0004e3cb2959121a0a0324060ffaa9d674de45c8031b231579a3604589f92c01449b905f456e0b5ba28085f2caeb74af4ace031c03fa5dd284eb7c1f76012e82398fbdc1ec76fc700af13b54da20729720116daab807da433bbc30034c58eabe4980307fdafa20784f3bf9003afdb6f800d2dd1cfa89370dab3481b203e47fc578058b6b6fc10e91ed7ad8790491e2ab1b205b4410550c55f3b6ff914a765a0c0868c761806284158c5907da5158f7ed5030115899abd37b0008d0000f125079a1e4fade09dab2c090f2daebcb1051316d266817065121a7f64f3c71b1c004bac4de298c492e6e2802e21dbae649b6e018c500e0dd73f297172a24ffe581976b4bbafb0da72030c03f6c77d7d583d41e403960312f013b9fdcc3ef64c70087e7a23189be25285b92062354d7886d5afb7ff14068163787aa56c99e718e0668790a0c3695047fdc700181b3f72cf3b11a378a0364e73f47286664be4302c0ccfe975d49c205f8074c62bd04ca6177dbc5031445d55fe561c338e181128c4bf73842f25bd01c97d6a034831d2e3f8a00d792048e1822c401cfd0c13e86202e99860077ea83bd67b5273d040eb3adca5d1dba9157e003398defa643eda40d9cb00e0f90549a1eb4c17a00173bcec6f720b1ef2c700e484d254a3f8a4edf811b2b1fe67a5f5b03eb1c0ecb8dcc9157d343f7e0151d1b44b34049d1ad1401ae602f32c2127d99064806f03fb6e3c5e1ffbd02dd6a5c1f78127b70769207a4ed6ad1339402e40e32d3e335f87cb6e00cfdf68a21e4bf95fb14021a07995b526f28760063fbdbd3022006ddb140e00af10689ff5e0004fdfae7681889ebd140cb2399dc539aca3760043275f93b9e8dbf3f1403fd055eb614022576e2807b7342bb059d4428c198b4c0249943b78bb14f6df7ff407baec3e3763bf009cb5afc183146ef1988986ad81db788386902e4edbe3064173010a224b9aae480741dd64ea65318d4adc0dd5900efc201ebd5d3edb78c28b041326045d93c87cd00d9d481872d8d215df8007df383383d48352ebdb4d50039219f1559057765e6fc580c54c961cec5024e691b5ecc66dc9d803357a189c68fae6a8f527d50070148a256e37169d685cff0259377cbd6314048df3d8d35f2f75c807be44896c125371bf9eed100ada7658a1bf4f69d823acbf31a624b289af2403596099dd25220ae7e00e39261ea5cecf399372406ec61707697407a5e806c870a3d63220436c734d1036246d41b35d5726bc7f8f1a8dc812940c903ac1b855f80434587a01f0b5db2169f66b04db2403819e8554e519a5d77754dae0658d21d312884ad3a800468000667385128dd10eef5db6480f10266fcadc926aa0672c01d7da3a0dbe2c0c9e4a480e65cd80f7a265c0a68c900ffb74d58b7469373de9201afb0c9724e4200503c7003f28275d9318253518a06f1a38d8f0c30c3a47c700d07d509f0d45d14756381b70ba1af18d313c4c103c455428aa59184638207aa37537be9dc0d4f4039c3593eb8e451e5e801c9680a3cf87df3afc0800468001e8000a8000580003800018000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22876375624) (instOfNatNat (nat_lit 22876375624))) (@OfNat.ofNat Nat (nat_lit 22881766492) (instOfNatNat (nat_lit 22881766492))) (@OfNat.ofNat Nat (nat_lit 3544901081450975810276978052608561629300195101980922941778217000376419282620026644168020492578595545290135660117900975189445304662736171965277080114789183204452160672394365658876318411034646768220475510543689310365305483883990612310191760454562450045745572672263670000870243648840133769833803587795322209378343411267825558105332341355107816866569925827757946969305479238553750583497468999478929081651434526666408812467248535388169392554987947262054272068389358392925927018560148024939413538941877019209094935834908167796413577727196474120319622729156973454542323894851576050472638822968906526027315417478417154988796153254500486546781209428121172476183331462925653004607841190730915496026480428555013340266862835394394626548688727636308211666736767408470534908939399089140311832024351352672352179273757108199578143179386581882949870732209728446131473779851609072538319843400447008892108885790979932885391667124068996929394766026990390278274886070966107711993424346941894573235364588651502219454892442326972884256966989949981511470934878010400803016280616987339042532509664237615090310562491405561168526157243991735487922826415995759747099876772744085283299079481684799187807313849851113494603929655839105270996020114195087143716177049557010860237074428549308233670074431575072094529187225076416373405382345366288988775545245848924198646234260991298924989002320430249550237248768698859849500714303269128143161905057516123845087340271035196367175508685493678838666381851674928094594179294292705316458316192077778830555830096215251324623702003120345690236471553533976628481722811045371176550647990522159222885360719246134569437965095205812590720374800060281931312907448708899489872096360676111731575523622170501063229932362463881604596632217197833523800981802831696186328641855131091895520328863531821239226773311909903265661251035595163889681203541479181252248113844230350222627463182848488490640211879445798729281844963434938071679629533791582895136557619778871660234474633904479457943272545769663566917299484102474071377555775986170739706292674363917350498607123014388064827450331949991723754863450096861248663444817144197133598475407728418222857864018557952268067286692909664357564650015389943399387359773130960182309933852702805092967263373532153848625855645163550924250620199116257014621639015533216908391394293941336908127918041636256887155338834163764112213634286513998687266568282608991518331267823560064737717296899981030513186261961753869653985663200858255805455188594466821600779485186144491832056295692647583616183774054631177627699332393126770262981340830057487143068458419950932162396449797671846751810671748110898222151177751677238938175166122574692491178601601291996537722868473592181779004761159990056590827274244130170096321995345981599821175886217912960260590478263329228416708687694454851525132741063922946717698976568870111808786398103305759080140580257757327669426173134893200211944798321022104333014324584797470957012030398740513589217938744886458947633147709482309425958724964149722150718351097174307153996556429920627357165023437582737505759999868221431298358408098448351605483289726679123071853949126967059996572840315520296095971100890305836004061148007095521224954505292399014503848645931429617394223464674500101009498692742260374595613932928507253955353567051355683551987844155112151197947960904562489194502946821) (instOfNatNat (nat_lit 3544901081450975810276978052608561629300195101980922941778217000376419282620026644168020492578595545290135660117900975189445304662736171965277080114789183204452160672394365658876318411034646768220475510543689310365305483883990612310191760454562450045745572672263670000870243648840133769833803587795322209378343411267825558105332341355107816866569925827757946969305479238553750583497468999478929081651434526666408812467248535388169392554987947262054272068389358392925927018560148024939413538941877019209094935834908167796413577727196474120319622729156973454542323894851576050472638822968906526027315417478417154988796153254500486546781209428121172476183331462925653004607841190730915496026480428555013340266862835394394626548688727636308211666736767408470534908939399089140311832024351352672352179273757108199578143179386581882949870732209728446131473779851609072538319843400447008892108885790979932885391667124068996929394766026990390278274886070966107711993424346941894573235364588651502219454892442326972884256966989949981511470934878010400803016280616987339042532509664237615090310562491405561168526157243991735487922826415995759747099876772744085283299079481684799187807313849851113494603929655839105270996020114195087143716177049557010860237074428549308233670074431575072094529187225076416373405382345366288988775545245848924198646234260991298924989002320430249550237248768698859849500714303269128143161905057516123845087340271035196367175508685493678838666381851674928094594179294292705316458316192077778830555830096215251324623702003120345690236471553533976628481722811045371176550647990522159222885360719246134569437965095205812590720374800060281931312907448708899489872096360676111731575523622170501063229932362463881604596632217197833523800981802831696186328641855131091895520328863531821239226773311909903265661251035595163889681203541479181252248113844230350222627463182848488490640211879445798729281844963434938071679629533791582895136557619778871660234474633904479457943272545769663566917299484102474071377555775986170739706292674363917350498607123014388064827450331949991723754863450096861248663444817144197133598475407728418222857864018557952268067286692909664357564650015389943399387359773130960182309933852702805092967263373532153848625855645163550924250620199116257014621639015533216908391394293941336908127918041636256887155338834163764112213634286513998687266568282608991518331267823560064737717296899981030513186261961753869653985663200858255805455188594466821600779485186144491832056295692647583616183774054631177627699332393126770262981340830057487143068458419950932162396449797671846751810671748110898222151177751677238938175166122574692491178601601291996537722868473592181779004761159990056590827274244130170096321995345981599821175886217912960260590478263329228416708687694454851525132741063922946717698976568870111808786398103305759080140580257757327669426173134893200211944798321022104333014324584797470957012030398740513589217938744886458947633147709482309425958724964149722150718351097174307153996556429920627357165023437582737505759999868221431298358408098448351605483289726679123071853949126967059996572840315520296095971100890305836004061148007095521224954505292399014503848645931429617394223464674500101009498692742260374595613932928507253955353567051355683551987844155112151197947960904562489194502946821)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece512_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece512_q852_oai
