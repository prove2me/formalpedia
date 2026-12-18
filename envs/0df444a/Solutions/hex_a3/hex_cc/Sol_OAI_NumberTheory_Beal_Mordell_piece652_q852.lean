-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece652_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:51.393292+00:00
-- url     : https://prove2.me/submissions/6b51597b-f62f-4de0-8cfc-fede2c4780e2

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
private theorem piece652_q852_oai : Chunk 34997622036 35016503328 :=
  certify 0x54138aaf1973be1fca181b5c1737033d85c81331c0263711e443c7eff77e017dd034bafa7116b3f01b89370eb309795b806ed53f132dd0c0ed41032b58b62080749e7204de8e2518f8476bcf4060601de98a9a77cead36f5818195ac5b10403a4f38f981811397b47b8612f34ff678f388379bcae54fb09a0158312792a395e86b4300a47d7a9f23f5056c4a5751b200b7fec19c9e846d3f05827eef59353a438a8e013b18087a4bce47f3f00e730d65ba4e0aefeec021ab81e8234f631e4ab96c0b7022c604d5217f396062b3e2428eb22aa93f005342d376553806b33f0dc6b082d6614673c042ce91abf67d667000410000c98dfee9e768bcd0adb34d012c79d8f46fc3880c8638029e9eddf882bc803d00e468d379d249958b8200117ffcbb168e3babf021ee6fdd981cf61e9e1806ad4b919728a49d17e490094ef47e785abfdb80731305609af9157603f9ced900f171d571e7060371e9ac0fe65581d38ed941ccf00db904cfcc858253fd63804f48e698320c56eec02756946f56abde0f5df960713bf40770aeaee2000be0000fd043db6fcee3232eba3810614135ca4467c142cb2c0203ed0fb266420037e01001ee090a7d21953e470304ee0a70d377f8734a38073aa5bac861383d8d4c900be4ca3af20785352ae381f6615abd7d913093d01e7d0e5fcfd4b6877a0139a6f31a1a94881b430017466c8ab01977ae8200993a8460a7dfc521d470369bb9a9e901dcddbb2a580082bed95bd6c165fd0c0a14301a68c962aa7604a87a179d2af14d402d576d5ed4b1b299e803ddf3f2e7c67026b094900ffd7f2951a218879f81d582b701c7f087d254500688c1ddab4725b9d81452a5187ad2fe2064100577ee896bbf9eaf0c8c9d6b807300c02b4b5ebbe294641302ecc6b5016a4806f640e5493e93dd3d00b88643464c57b5a7c63806bbb7c6cc8222b93d02000b2000006ad35c215d037fe4e32580651a869489557d91b892c035d39b75aa5cd2ebde28051b008469afa220bd0148dfb5b66f22ce41f80598e9b20256ff899c100ee2ce3e08f5203f11d920199fbe3f127808e3bf010a74d5ddc2f5f5aca18064d587b06155accad450112f4e0e5f9704846892d63b201d846017b30040ae3f1c762cc0e3b594e35cd2680973799b4396abb58002a7fffe98ebcac2d8a7b7ffa08019a2bbadb625bbdeb94901950afa0cb423e8e20992069928a1c1bba3fac0f470328206f6d054f1639f80465b8de3c27aade4b450151829ed8f783ce621e38072cf11fb37449b035d1c061b5c28165dd3a8d4860493255c761e48493b00e02dd9ac883a1a7d82049f577659be50c04f4030db90f9aa69815ca524815df669bcea0a4270c100f1e75033099e5b968204c62d44d4af0c17bb013415c0dd2b08ffdd8028c898ecc805f68bd00b7af4d5520c744dc5e9206496db8a603d5b33b03172aa3488f684b8098a015c9a18858cb005d2d5b3407e0eada860e8965f71641411e49ed2332652404476a47da3c0b79c8089f1cd4a3a716f2c684ccd5c0c062266df5255e40013bfffda5f2d5a5571465bfd4bcb00df909de5aaecedc628a06997f06abd07a557c7140a558b99c7d048c62e08067e2bc05b61858e3d00d4d0763d971c48a9a181d1030433e3c2349efc0fc5beac19d8afdede813021a31dc8a53b2d410104b5d4e1039d7bea73a7298199abe022b24f600095fffe0d1064913f7f33224b7a581e628250fa1d6a07350c028a73b5612821f88c28e011dadb0ec254076817140cacb559d502bb479686015a3ea9e5551e3b7033181c56ace327d597a3818ca8adb538d638db9c12c0d62025fee0cff9d3ea281b27a066e191cbc0800237fff61a6abb837399afd7378e006c5625bda53f1181b7240c4600ae08f0bcb369ce4806e34e6e7b81481bc6292c08002180013800087ffff80009800078000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34997622036) (instOfNatNat (nat_lit 34997622036))) (@OfNat.ofNat Nat (nat_lit 35016503328) (instOfNatNat (nat_lit 35016503328))) (@OfNat.ofNat Nat (nat_lit 25051023143476571991497101683601314601602408131351831648195698821074607172784162040451380446266468627142553993756759884542120591255607626410101751104876218705876546964981591861207027933690744635123535405251654735632487562704115350956356678657093317133375080621728048432977050765204412185319532151788961333245203960502300760523175314890297156381042237129574724746328005099437580565942096434693659983359551855470672916361062991397854157601287780248432084386385882531031661577626109131110353215900380884891502183016272353884750202439365661191701532770930603878319831475774886211520851733223687083228828159855121437806333587181439278140085168164290879900188762798100455479661454028823654006353737123788106579660632320317197091158677606743447137823301381679123021584796643011727145663772269604335496732440152935027353157076581371925121369688379757746293316346984652056344478712444468415971056155360658213657426334129673141314029091392810104109917740080519009183036448334331344597757215569125769789878529585159735238736478385570698916593812888517212783096458455940590033509225904802035780739620048820844428296788753511709505985303559510287075755637386033186968632350887726426205279969994624932583959481910755715115438868284290962579031620415408485536434430951289865126154354984553585294739550880524512619456115950082726165768083747700665199661324749775675819998012191780452115970759085143982409144699209665677397496365484023754968788384870842736039776544249201972793728152000973172069647581484355987474694911015701299793533492266897093197680178938831700369815566609456537880743596982409677889444922549967221433249647314809048312891239787898015901739571335109182916370831152471452056746186436577034425549339708926631844251084315221651261721114313588427030850232190202409895853594020774263486854397706793802235384475254823163125263465905805419401951004465789149571148364216969355066513631038520194647026146463244265729283819846218994150737586737709607017725254864619320175302084925927337724685235100061097589843699656264105964213825100264818560192391804378167974451702787029126042070813699260924868955822439220594176505553255347370342890348050156383656281613578446665295245884076953227228646684426136454402037836499378662709506008173875740554841708254474329460098199355094791082205478060330227688332333525927165284070263177191420136176490342879282793375026778326895607695363287148223442132524219880272419102133293708447800079280040389842117030428993892633510622208484318433187054632083323492804365593857935848401217894682156503470369045558799664423354346058977199011964764840457760572644820157636117412579366175428967711863026642950702206990299862509127603213467791173024679395851170193061163973029445129965350072590505750117666194766661433475417582776173961937701115057817150967011225811237117426358586587586436170518348648310141024609490838919810509456516392761728331059859467217800161883855437522095878605704490630225762565399571801335240790705587281383583050893324348087779533278292569474309521401991165197932611486749257299407248509711216900280982645140305772040564549065127558584167732759183982352620113494192983127887759309838313320073899029945659444375483958787635762185240780346747921584428687932645825078752235140619107973481316701535237426798146265990669871343041752776763898204968299215234873873372801747182443478201311949953083165612244087867250835464) (instOfNatNat (nat_lit 25051023143476571991497101683601314601602408131351831648195698821074607172784162040451380446266468627142553993756759884542120591255607626410101751104876218705876546964981591861207027933690744635123535405251654735632487562704115350956356678657093317133375080621728048432977050765204412185319532151788961333245203960502300760523175314890297156381042237129574724746328005099437580565942096434693659983359551855470672916361062991397854157601287780248432084386385882531031661577626109131110353215900380884891502183016272353884750202439365661191701532770930603878319831475774886211520851733223687083228828159855121437806333587181439278140085168164290879900188762798100455479661454028823654006353737123788106579660632320317197091158677606743447137823301381679123021584796643011727145663772269604335496732440152935027353157076581371925121369688379757746293316346984652056344478712444468415971056155360658213657426334129673141314029091392810104109917740080519009183036448334331344597757215569125769789878529585159735238736478385570698916593812888517212783096458455940590033509225904802035780739620048820844428296788753511709505985303559510287075755637386033186968632350887726426205279969994624932583959481910755715115438868284290962579031620415408485536434430951289865126154354984553585294739550880524512619456115950082726165768083747700665199661324749775675819998012191780452115970759085143982409144699209665677397496365484023754968788384870842736039776544249201972793728152000973172069647581484355987474694911015701299793533492266897093197680178938831700369815566609456537880743596982409677889444922549967221433249647314809048312891239787898015901739571335109182916370831152471452056746186436577034425549339708926631844251084315221651261721114313588427030850232190202409895853594020774263486854397706793802235384475254823163125263465905805419401951004465789149571148364216969355066513631038520194647026146463244265729283819846218994150737586737709607017725254864619320175302084925927337724685235100061097589843699656264105964213825100264818560192391804378167974451702787029126042070813699260924868955822439220594176505553255347370342890348050156383656281613578446665295245884076953227228646684426136454402037836499378662709506008173875740554841708254474329460098199355094791082205478060330227688332333525927165284070263177191420136176490342879282793375026778326895607695363287148223442132524219880272419102133293708447800079280040389842117030428993892633510622208484318433187054632083323492804365593857935848401217894682156503470369045558799664423354346058977199011964764840457760572644820157636117412579366175428967711863026642950702206990299862509127603213467791173024679395851170193061163973029445129965350072590505750117666194766661433475417582776173961937701115057817150967011225811237117426358586587586436170518348648310141024609490838919810509456516392761728331059859467217800161883855437522095878605704490630225762565399571801335240790705587281383583050893324348087779533278292569474309521401991165197932611486749257299407248509711216900280982645140305772040564549065127558584167732759183982352620113494192983127887759309838313320073899029945659444375483958787635762185240780346747921584428687932645825078752235140619107973481316701535237426798146265990669871343041752776763898204968299215234873873372801747182443478201311949953083165612244087867250835464)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece652_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece652_q852_oai
