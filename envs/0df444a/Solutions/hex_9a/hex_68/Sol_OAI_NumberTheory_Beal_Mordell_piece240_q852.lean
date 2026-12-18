-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece240_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:18.038781+00:00
-- url     : https://prove2.me/submissions/a8fce8c6-703b-4f1e-a9d9-9560b7d4d80b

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
private theorem piece240_q852_oai : Chunk 7566149824 7566175564 :=
  certify 0x25c26db88ffd79f5116c9019a505908e3a5a2f7423813063bbbf913626284102008f7a77d9648c3fe181509a71f7b11f965cfc050e00a7790274da67e0222475a3e3da5ca3b00b8a4f9ccb2784d7201b426af9f54e23818cd2405fe3eeb3ca3a20a7623960239860a1ed574e22f408d07df12debd674d4e89604206b2bc7a7c762ad2f240f2729a3656d99315e801b5c27a8121918875949030446dee95f39d317a06c9c6602af673b63b01d9a6b010ea393772024fb117e746d0d37019af45a4c71642629a2380fc348a2e7bf565c26049021857885e0f143007a03a3daf681e7482dcdac700a2c08a4fa0ec1df1a18103d0037612f13593d0346653d536f37f9ff2a3804f241d6a6681908ec0d3f680cd1cd062a7600c45d14520f515ce408ab9103edbba438760464b6b70f13e0d0c44300d6dad7b38650a2d6e8a01e9c6305afc6234e403a1ac377a77b2fc9e808ee1127fef1876c72c500fb9d6b8b30667db62c883aa00648332cb4957c0e3e4d6d3a83970195f47e026abfc4f309676c9e9e4f9964022827bc86607b11c7b2fe448edb0c4ccc02fc56a2880d7b68007b0aeec80d732e4f7ae7e60dbf42dbd604473baf2bbf0250ae07209753768d4e0d3f74f8920de387daa042e6680802e1df65f15780d30c0ccce4c705bd973b83d8a6810d2e2271f7037bdfd0c03efacf37171c453b71eb8aae01474295946f07736f35b44a7856d4f18fd0249a014606639fd68be1950407b3f373ff7374d4f7d4960074b2f0fc5813df3904049dc5141273a15962ea10cae05d94337db0e6b8d3d5e681e4fba3b9605d819600a12a861622eef4abf029980cccc6c235bfc8469a01a493fcc3daeee01aad16b57019b6c0c67a0d9f9b779003084e8da26013eff2c0450d9f9d2cbac153008886ae05613599edde4b3b2bcc41e43c9c457ba489601401ac12647fc11d731b1440dff105c7b88c1874c94cf1cc2dcf1a3cf132c02a670a3d53bec8b4dd15caa81ab599be5bc48fb4e99fd22442d32c3aa5a8a06ef6b8643997a44e40bf809366766fbddbd62812c7244b3342aca6afc04d78eb5075f1e581820c56a809db8cf6244c96cba6fe0d5b711aa2ed9e8011d074c5a63b2463d02c74dfa6c30b5c3a14392071972f8f9ce50e9bb00d555eefcd4e81a77b4fc8aa01735e42d5d0eec3a20254f37f94b8777ba8e00a5684dd1027ef4e40b39b5334f372a45f7228095cd360b4f2465cdac536d502d3fe9d6454fb61cd5b5d37a1f7b3d30c11404e84464fefe19f5e4b170a6047107c778bc80c3899712c9f38191e0a078e023764ec97f99bb16a88734092cb5f5715155bcb8a81b557d27be5c7334f03936ecc470d052775a180476ac6fcf4fb2431340d54c0594b5b6be249675321d9168e5e01286a4500065faef8328b09b8180d0c2f8aebe223b091c0af816a9e23e46da8084c054a400f428ed40aa595c0f13344ff4424731c7c510d29068bc9dcfe3ba93c0b6a97fe7b4f166bff854b5ac2bfae6efc045df1dd70414b4b25579736c814360d3fdebe225b8f701363df7e8813e306769a0359d738df2f3506394301101ff837cab3374457ed46b20586b787e7298c24e3d38c5247f16da60bb83e960719a171c1704b35a28997ebbf206cc07e0261f67c9e7f60cee98df43d640e6c9e2257a9b116de556551cf3e0197b7ff1240640fe9a604e9648760228891a3eb278446a144b00f61d6a4151859966eb57414df462f71f140e9b46f036dfa5df87e00d12380f07f1a2661c3240dee91a9055296654cab251e1805c5b5914903af8d7e6c693804255ccf683d0522986c53c0ebe35f9b1a4d9edfa61f1fab087fa56c7006cd79d8396ba195d8073e9296eb552a52194cf3c0d9100f185e54657a2b002dee051dce1da4d031804bf38e689751d805b280de96a71289d22e9e5503e56cbbc33bbd19716ab6c0593f7b3b674cb2c09d30c495b4db4e2cba2808553d26d91ae4153c9f2ffc5d03214c1a307f05d6179fa3bc3f2d2e61414f0a9b7440f3990c93ce02965b0d0dfe846bbf0b8d9df240a8e46ab09975574e6b39a33e3c7ed0995240346d230f60ed7a5a04667fac81bd3b0199b8611c4ebe3c7e642001ce4a6fcd00a8808c2ffcf9604ab778551b6ff652a6cfe9d9604fd9d92a50e57f94ac3009bffe139c1996b15e111e3b2000ab42d32dcab3d3f1dcb7100ca1f669a8668818cdeecb0125bb0d4c9a0d9f758a4460598a0640fd4ce3cca2d8005280010800007fffe800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7566149824) (instOfNatNat (nat_lit 7566149824))) (@OfNat.ofNat Nat (nat_lit 7566175564) (instOfNatNat (nat_lit 7566175564))) (@OfNat.ofNat Nat (nat_lit 52680501972506695442855503300185049488410716250757678449743998718669855617452790858838256172325398694815845583814607932252661037137768788860674596325705080317656478825039710245826473526456738511629262525357016084992785784280016912257414878653865940049595947401396748710473009548681624119810105901504767043133893038755749588523351076948882648553297592112190983394189409645035819061513656685383676466247084658784163800043589578240556771954922315647257273901607296191462783405565288910495985629582570028344767925330552652413268148563498980789054541663526972719408596744706356363621296254626109543390427506573021627722177919810354938235831813072859274637409455239608501050928431330259096542806993336787245133362472796574154443549202875001714178551382664121086713337840414476515655784317428527677512943335481588654194980218137738804856315161863646072508982561974648132323376879914867032343855557846155551919580498359217072690027521658001265400813926471111160844113403562761417884640777384468811797147456786383855538523857462118366898568256006052903825603410903226131325600976944567790474709734263182872317981843716336118100133241438820030496271928246723722523629486288995871918289926141469121369359443731699339041376889116026674490974242975600396058191396469163050150602346415096330036908694653074603808637822507270253029538065902306466054553015988440712472607253381799110796197087251941014244311111076801295515352352763632410166849292535157412818661905252237494748769550315009171846600457052305176000285985445272096821969069432864332039045283014883508041365096158641436205401923507351944639412856027048495008244954570606146505074556380612081716007367942999372319217151941957655354620381310747089325722446745060701502147298420728298477666296883959722148598332994337399107045651742859517896087991864038069986357640108902553367171082124981892573434435453225098501590726955029104136006159258846617210001535968665918330346820421897169401950479612147683900482466229358162506547603518739048356117889070323211859397382883371014460817956895673910033908903051703862795827291285171800214620863456064651768765334712981472466407860014970989370124714037878292381535076935491457143156594472230565693426143066602970744723841419948327479232613812580345053322660247538478820787899813001657329343528457498870892890834808541431961382647876301014290575043976749580302248203625642084160054905542248329617310049615972944764449246766870870316240938100938564371811065748348094648813716027829384374995727863790550362855813040042961438836474639746534030764585346819949409183858949989459247932998953931825712622333619924042849412534627215635369581564177718519684476279476756251654102269426400810341604556629395804004763743176032055189246639947459618796423425344466281252671154700650052268574185943742031924574230506157151075148457787486850994499984044184058280070660274420163730889134350640886035081322331875562124016874854201440397360023338889310492547345769397408617257203988267589977252524818494224791736292039973033343215274588098732616496991050161533527315811492086830905184354487119861668006061904956755302009551132892821876705206085758239321941295019426993645612343178485774232720370249435880748190844395366135169207778475365461839974412825274211620235079704076375964298390334887326657988841581825218449925554225690562083985365837870809128683449921281929638499433773346212736038626497606128502442752545084659430363582774552148175307243882176867472320091429058961146268641405785246102933361189352289186416071096759308490060916698892970626873169942838421182460916040258833376205557422640622287760653931660157146319141580817768071825312967304220751809976487041161587539631308270422974528522064489111095915949814040900695059361643305645156386422099946092483496779560293932259385105342253108332927563106974497755610723896111104153375768459416462831082794711573002740251593475257245224434653502530965713738842835280626872489313042433) (instOfNatNat (nat_lit 52680501972506695442855503300185049488410716250757678449743998718669855617452790858838256172325398694815845583814607932252661037137768788860674596325705080317656478825039710245826473526456738511629262525357016084992785784280016912257414878653865940049595947401396748710473009548681624119810105901504767043133893038755749588523351076948882648553297592112190983394189409645035819061513656685383676466247084658784163800043589578240556771954922315647257273901607296191462783405565288910495985629582570028344767925330552652413268148563498980789054541663526972719408596744706356363621296254626109543390427506573021627722177919810354938235831813072859274637409455239608501050928431330259096542806993336787245133362472796574154443549202875001714178551382664121086713337840414476515655784317428527677512943335481588654194980218137738804856315161863646072508982561974648132323376879914867032343855557846155551919580498359217072690027521658001265400813926471111160844113403562761417884640777384468811797147456786383855538523857462118366898568256006052903825603410903226131325600976944567790474709734263182872317981843716336118100133241438820030496271928246723722523629486288995871918289926141469121369359443731699339041376889116026674490974242975600396058191396469163050150602346415096330036908694653074603808637822507270253029538065902306466054553015988440712472607253381799110796197087251941014244311111076801295515352352763632410166849292535157412818661905252237494748769550315009171846600457052305176000285985445272096821969069432864332039045283014883508041365096158641436205401923507351944639412856027048495008244954570606146505074556380612081716007367942999372319217151941957655354620381310747089325722446745060701502147298420728298477666296883959722148598332994337399107045651742859517896087991864038069986357640108902553367171082124981892573434435453225098501590726955029104136006159258846617210001535968665918330346820421897169401950479612147683900482466229358162506547603518739048356117889070323211859397382883371014460817956895673910033908903051703862795827291285171800214620863456064651768765334712981472466407860014970989370124714037878292381535076935491457143156594472230565693426143066602970744723841419948327479232613812580345053322660247538478820787899813001657329343528457498870892890834808541431961382647876301014290575043976749580302248203625642084160054905542248329617310049615972944764449246766870870316240938100938564371811065748348094648813716027829384374995727863790550362855813040042961438836474639746534030764585346819949409183858949989459247932998953931825712622333619924042849412534627215635369581564177718519684476279476756251654102269426400810341604556629395804004763743176032055189246639947459618796423425344466281252671154700650052268574185943742031924574230506157151075148457787486850994499984044184058280070660274420163730889134350640886035081322331875562124016874854201440397360023338889310492547345769397408617257203988267589977252524818494224791736292039973033343215274588098732616496991050161533527315811492086830905184354487119861668006061904956755302009551132892821876705206085758239321941295019426993645612343178485774232720370249435880748190844395366135169207778475365461839974412825274211620235079704076375964298390334887326657988841581825218449925554225690562083985365837870809128683449921281929638499433773346212736038626497606128502442752545084659430363582774552148175307243882176867472320091429058961146268641405785246102933361189352289186416071096759308490060916698892970626873169942838421182460916040258833376205557422640622287760653931660157146319141580817768071825312967304220751809976487041161587539631308270422974528522064489111095915949814040900695059361643305645156386422099946092483496779560293932259385105342253108332927563106974497755610723896111104153375768459416462831082794711573002740251593475257245224434653502530965713738842835280626872489313042433)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece240_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece240_q852_oai
