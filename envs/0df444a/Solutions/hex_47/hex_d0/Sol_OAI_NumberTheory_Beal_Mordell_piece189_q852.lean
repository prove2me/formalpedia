-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece189_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:07.51177+00:00
-- url     : https://prove2.me/submissions/1b76dc9f-a10b-4523-9f03-9ea4c2fc793b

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
private theorem piece189_q852_oai : Chunk 3822204045 3822539616 :=
  certify 0xeb8d4ab9fc36490b974702075b8161b3d6f3183192042b8f4b6ed6c4e885040ed0ae2b79c30991e5e2812dfdd9eadac5336c5b49016828568cc9bd22d468a03a98937ac6562772f45240689447a77fb7b1f2286013a4099d9ce05cd75d1405588bc4fe044a28ea0814cd87c52ba6f8cf6f91c0776eb574bfe5fd68de8e04aca29954fec0085b84701c5d672035fb663c28202a34da7fac199b911447014b3c2e39610245438204333f15e9fa344dddd140772fe6641e208f17728e029967d63fbef242e3430239aad6fa20730b952638140788403fbe380aa945006e28809a86085997a0306632fbbd600e96f43024358c5caf5a3e7306180c1091299f13a02be945033dad1d417b5e4daca1803d6e16f1f69c004e70c055fd16edf25f1e96a080e13010e32775981dec5031972bb9cdf8fee67a03ace42c0e920eb17c7140810ab979c19449c7a080fcd577cb65211311145002a952a3d797aad9d80bf374b5aec6c460310c09be024447466eb26f86054612a4ea79b193702c46fa4aa08ebc75d81b708194e3ed21974fc0a765838bd2eda03d60810db7341fa90896114101fe1e7839b49e920ea18010ada2690d17e4dc09170af64aa68f2ff386050da3da0eecad1c1d04080be8f4df7dc404f2080c29b8ed34877d68cfc0c4e95e9422fd9325e8163b030b5c1644559410144f16979db80cbb382045d8e99e303fbd0f94301c978883165501cd182036fca182e02817f7d0408bc9b190e421afee57e4810558d722e70dba94c10228a0327dbda57190fea5812e89e92ec7c850cec036c92c03d2990e07b86062c2109492777c8abf01dd9b03b568e6d837a009cbaea1e2c935faa4b4b03a65fad8df930ab01186580e01e47443f5e94687eb4d0260d30abbd937127203b34c5f9e71f343f58f2406dfba5b0ad1354d77e036d5c5f59dca2d53f44d3409495b537a3720c6760342c274135a0527be7a5340722e768ce7fe7bdf7e04bfaeb37bb9b87bc6c0d340ada982d4bf58e0bfb3a960641f1d9946947baf2094b00617b6519b28b6127a042264a5eecf0e037e4f33406846e00e971f700a007a68072cb482ffd69997aab12c08b1e8cf58401a9ab7e0655e3abb09297485774702b365779a01bb8f9d80fe73579d77261a3601f4d01182ad0976dbc8a2df81ea3210a2dab3a69326d2c0eaba3b96060864a7604f5220c5b2e4bd0920f2407b8e13fa0b43810c3fba681001f8ffffeda1aeff113415884c61cd01cd8f1e894d943c8ae989a04c3b4f3ba65ffa8945124072ad5fe3c02c5f2e6080de29a9be446b13088f32c064030aa3bef57379392480d86943b151045478d71c0775b038b7c4e46c0bfa4811628d496eadf5623f0c080163800b28001480011800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3822204045) (instOfNatNat (nat_lit 3822204045))) (@OfNat.ofNat Nat (nat_lit 3822539616) (instOfNatNat (nat_lit 3822539616))) (@OfNat.ofNat Nat (nat_lit 9992910901275333707807566744150584879283453155843280464638953571907454891194961131528212184256408667083649769758272315087741900457224527195302891374898201824014022405166085793960993960428624817869543276905779891366411476663300032138001254071482032939950034083692178590614976112228089998150970530053799379018601388382102015840680330201245797949256263262497088577014695936623377261380807273303398501946848511941388395179887384750234679884976818410156542351842769369369469534222639577630562372653501441184379169085914794956206283088724713645340014693161150250109194427582293166210553464883392982558022921833993780965372980971991707396499197183681746479556697324814728986883623178647337322854507874083004361067130464580580078273779678317163396002197412618369627080468534002115137474208879898942632857033855323678639481504949073060730900371480215495308340615620356192152994383576726014155395137710951735375742829929496283449991959943001618117087885976212200784919655230882966327603365615923958106950041118325960086713689563644162890003962856517694503131749036157846822092981340182635802308585542861626861347035814325411005226590605848377430277058400842235257925570960396664932728871220290742510993649884980034332371485768299352273168019473553935512943701122581949866001160946276321975226849981387248102499587213016128226360260741686119661338892511674615164059675183324507947192353365654723319972853127791235781542823862458458088502396953387177965756738189067512687589122706131571637197788290534595849954429984973706229910053156581577654264328078529706755214939441902372272107805559408183517845882603316621273600907632090990064119767656280343290349783410391373297887446640678215654906298703147347931884756334806459982867248485508855370503699310594664878435877439720000428443495358088272301700025315563353147127639955756205882421579876792791846638675854532359766613313597290327872493234121949416976088399917527261947249502907329930739469434707686271386225637036562997436442929773613841299219850618055699974427877806158524865071589928596670350702393111129629856681015268251196469531503797330973754926185578350601045666586940248719562583236965036983498191591760350716773412519739886783501541841886755852851089755778872007586737506354818760520222035112776773197785557664403199703146466541217548424788885376708018186466774735662510094692800329002095980999316187668344549454959678389837660320333526784365602547759054848) (instOfNatNat (nat_lit 9992910901275333707807566744150584879283453155843280464638953571907454891194961131528212184256408667083649769758272315087741900457224527195302891374898201824014022405166085793960993960428624817869543276905779891366411476663300032138001254071482032939950034083692178590614976112228089998150970530053799379018601388382102015840680330201245797949256263262497088577014695936623377261380807273303398501946848511941388395179887384750234679884976818410156542351842769369369469534222639577630562372653501441184379169085914794956206283088724713645340014693161150250109194427582293166210553464883392982558022921833993780965372980971991707396499197183681746479556697324814728986883623178647337322854507874083004361067130464580580078273779678317163396002197412618369627080468534002115137474208879898942632857033855323678639481504949073060730900371480215495308340615620356192152994383576726014155395137710951735375742829929496283449991959943001618117087885976212200784919655230882966327603365615923958106950041118325960086713689563644162890003962856517694503131749036157846822092981340182635802308585542861626861347035814325411005226590605848377430277058400842235257925570960396664932728871220290742510993649884980034332371485768299352273168019473553935512943701122581949866001160946276321975226849981387248102499587213016128226360260741686119661338892511674615164059675183324507947192353365654723319972853127791235781542823862458458088502396953387177965756738189067512687589122706131571637197788290534595849954429984973706229910053156581577654264328078529706755214939441902372272107805559408183517845882603316621273600907632090990064119767656280343290349783410391373297887446640678215654906298703147347931884756334806459982867248485508855370503699310594664878435877439720000428443495358088272301700025315563353147127639955756205882421579876792791846638675854532359766613313597290327872493234121949416976088399917527261947249502907329930739469434707686271386225637036562997436442929773613841299219850618055699974427877806158524865071589928596670350702393111129629856681015268251196469531503797330973754926185578350601045666586940248719562583236965036983498191591760350716773412519739886783501541841886755852851089755778872007586737506354818760520222035112776773197785557664403199703146466541217548424788885376708018186466774735662510094692800329002095980999316187668344549454959678389837660320333526784365602547759054848)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece189_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece189_q852_oai
