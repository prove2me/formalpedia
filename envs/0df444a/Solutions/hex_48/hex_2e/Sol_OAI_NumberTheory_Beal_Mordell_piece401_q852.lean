-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece401_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:02.293048+00:00
-- url     : https://prove2.me/submissions/1b6e7046-9dca-4772-9c8c-64072f714d58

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
private theorem piece401_q852_oai : Chunk 15221330460 15226061380 :=
  certify 0xeccefabb4336d63700df381b7e248bc4b138a01fd790ece5c504370024bc9cfcb18804dfe0fe781dbf972294636acbf2e9929f466c6c6adbe2800459e1843179792db97cd007c066b8849211371f1d38671e627968d78f1400c397cfdc05d498835281b4b600751fdc18d3c39b6fe28089243427456a00939d8901d3b2bd460470362f2e38b226ceab1e1805699380621d9accda2219456c093641ef2bc91987c9ae08a3d938e1c02b4acd00f3a1adc14b09f055f5c8feb8022d31d960e32bedbc5e474880de1c568ff7a9601d3ecee9e363ab02f40ca036bb8f1c8b0509f396011f076165d50bc137d446c364057d18ec8c33d6f6de696baee6026e2aae6832401467e6f9929936065f3da88051bcca43b396f2dbdff7ea9a0e370ee27a6e48100d18f249ddf1042c10110309925ad7396fb6565807f48bd128d6316d1c1371b5c02735ae316ad1d86de63d4b4f41414c9cbce23340cc9907891bd90b35e80796a7920b7b76aaec0e81492244c555d93726b64dd28dc21f7c1340091e05990a11bc41c61ee880ccb8ca52e4dcf2dbbfca483c070d126a50ab960477aaa2cf790096ef401e861781a20c72518eea6880795f618996968edbc800188000580064800053d496ce9e57cef8d57e4817b75363cae9f02dbfb52c00298fc1b6984435690a48139720d77324716781c50086dc7caa861e45200992008570e4418cacfa442c7013286285ae2a4af927a380cd1254712c86417eac503ffa6ec48f2af19698202429f2a40a22b8f283140bd1f17707094ae00608101c458e932ec990afc0c6ca94984292d8fde80cf5fef8f313880cbd00a57d4fb678713aadf8a05845729d8384b7c6f4031f251d0abe26f17607b621b4a5d659fc5cc3009622f082691bc875e1120eb8186c0899ed3968edbe4e1c265eb559ef3136566807bed2aad69a4f5bb530b54c003c4abbda8ebc9a7aa0c0506016ab52f8a59c3615939240188e720ab82cf15a46296880f054fee0cc55b34e017768027ffc40b77a18049fff31235b99deed93ea176c00719f7f03162dcf75f8b27b2ce181800ec977cb021d23d604c55a5fb961805ce85e8ac20baeb4adc9003c06a0f32e959cc0032400024003240001cc90f2b419697a11b9fcb021fdee292cd70dcf163e580fb17cbf1246e3beaa6b2c0628b4314dfa03d15c3e481cf79fd4a9e3e6d13dec900876b5a9812060905e63810c38514a94db1c40231c0c270514bcae8c79ddb8e0304847ec12b8ad5926b2408006380049800098000380002800008000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15221330460) (instOfNatNat (nat_lit 15221330460))) (@OfNat.ofNat Nat (nat_lit 15226061380) (instOfNatNat (nat_lit 15226061380))) (@OfNat.ofNat Nat (nat_lit 2308901275208828890012222544086071829936117043429974690428418792979612693134558010419466696459535094059470034693477685281609965914728713981976544030000509842892355551926516092548471304340248061645970117591512847028835854962167617082765421978164613440391148460932426991800086578786745300784130469299497955044954970148834946674481502029525381478628131045287025927714547943278755918208578903378446953110186419212466313138017605324091311470261655039847348974990010567967620081798370084556719348598697790912014298009298738321505985025286335093820668195796089916445946341009756689356346656903939919547687769940054504147706838348346040833537680476589565883726547444082835939823880451757138886842102241109691651366686870644991375587260719171465794393875468544848507815111910294167530303748671778010787426132347911252259064744376405836334020996139886593879956052631314813298786830448022310362835955686269615889890094852318878509631002074528149125869674219146690987194614760596158329329720894024513347059754427343943005011801803849462027702975002886847191914932242261334424174768600222475367576002608970842972132004739854940754200592926085541360001149107547714066047433944779863840510825991743573886292448081032089941237820671732369068617366107414061210017900130836758528492259037809333684513176557673787288787056342686229376107397813857239462628381339755024903646166953296001867386515162090269420732996654809850599512286327366528229317056797795007823246983001302138810222276585503125373561005073433431899679310940889701066263492780687439813440001558694269379611651644644103022224142652360962848760043356325251992838643310993261380113664108970440209445332324727804908580745581168831211794829102910624049113642409514247499345775167891468813635937140571296733462754916985856811398333890440451123644454190077298658127684443609016712251270370541946883582101155521775843350722098229549876835645484200138239430127935796545567662380334699779757033434533515513402515582321076165352088190127509292643826299605913990581661710819895758108538799363870048497551584333414347809673733828991363704062098100685211438332231391816192669191167933904424338662091805106871086045307056344196288339560877797314328423527201525821417001269579594208854409219) (instOfNatNat (nat_lit 2308901275208828890012222544086071829936117043429974690428418792979612693134558010419466696459535094059470034693477685281609965914728713981976544030000509842892355551926516092548471304340248061645970117591512847028835854962167617082765421978164613440391148460932426991800086578786745300784130469299497955044954970148834946674481502029525381478628131045287025927714547943278755918208578903378446953110186419212466313138017605324091311470261655039847348974990010567967620081798370084556719348598697790912014298009298738321505985025286335093820668195796089916445946341009756689356346656903939919547687769940054504147706838348346040833537680476589565883726547444082835939823880451757138886842102241109691651366686870644991375587260719171465794393875468544848507815111910294167530303748671778010787426132347911252259064744376405836334020996139886593879956052631314813298786830448022310362835955686269615889890094852318878509631002074528149125869674219146690987194614760596158329329720894024513347059754427343943005011801803849462027702975002886847191914932242261334424174768600222475367576002608970842972132004739854940754200592926085541360001149107547714066047433944779863840510825991743573886292448081032089941237820671732369068617366107414061210017900130836758528492259037809333684513176557673787288787056342686229376107397813857239462628381339755024903646166953296001867386515162090269420732996654809850599512286327366528229317056797795007823246983001302138810222276585503125373561005073433431899679310940889701066263492780687439813440001558694269379611651644644103022224142652360962848760043356325251992838643310993261380113664108970440209445332324727804908580745581168831211794829102910624049113642409514247499345775167891468813635937140571296733462754916985856811398333890440451123644454190077298658127684443609016712251270370541946883582101155521775843350722098229549876835645484200138239430127935796545567662380334699779757033434533515513402515582321076165352088190127509292643826299605913990581661710819895758108538799363870048497551584333414347809673733828991363704062098100685211438332231391816192669191167933904424338662091805106871086045307056344196288339560877797314328423527201525821417001269579594208854409219)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece401_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece401_q852_oai
