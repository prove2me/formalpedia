-- Prove2me | solution 1 for ApproxStabilizerRank.general_lower_bound_1472
-- status  : ACCEPTED   (prove)
-- author  : @wdaochen
-- created : 2026-12-16T03:00:15.524575+00:00
-- url     : https://prove2.me/submissions/60fa4732-09cf-4083-bae1-0c1ac894a67e

import Theorems.hex_5e.hex_e7.Thm_ApproxStabilizerRank_bell_triangle_price
import Theorems.hex_29.hex_83.Thm_ATG_integral_label_bound
import Theorems.hex_5f.hex_75.Thm_ApproxStabilizerRank_clifford_averaging_tensor_power
import Definitions.hex_a2.hex_4b.Def_OAIQ843VT013
import Definitions.hex_93.hex_34.Def_StabilizerRank

noncomputable section
open Matrix
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq J]

abbrev Mat (A B : Type) := Matrix A B ℂ
abbrev Sq (A : Type) := Mat A A

abbrev F := ZMod 2

def signF (t : F) : ℂ := (-1)^t.val

lemma two_cases (t : F) : t = 0 ∨ t = 1 := by
  revert t
  decide

@[simp] lemma sign_zero : signF 0 = 1 := by simp [signF]
@[simp] lemma sign_one : signF 1 = -1 := by simp [signF, show (1 : F).val = 1 by decide]
lemma sign_add (s t : F) : signF (s+t) = signF s * signF t := by
  rcases two_cases s with rfl|rfl <;> rcases two_cases t with rfl|rfl <;>
    simp [show (1:F)+1 = 0 by decide]

@[simp] lemma sign_sq (t : F) : signF t * signF t = 1 := by
  rcases two_cases t with rfl|rfl <;> simp

section Groups
variable {G : Type} [AddCommGroup G] [Module F G] [Fintype G]

omit [Fintype G] in
lemma double_zero (a : G) : a + a = 0 := by
  have h : ((1:F)+1) • a = 0 := by rw [show (1:F)+1 = 0 by decide, zero_smul]
  simpa only [add_smul, one_smul] using h

end Groups
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open Matrix
open scoped BigOperators Classical
open OAI.NumberTheory.Transcendence.Tensor

namespace ApproxStabilizerRank.PlaneProof

variable {X Y Z I J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
variable {a b c : Plane} {p : ℝ}

def face (a b c : Plane) (X Y Z : Type) : Layout Plane ((X × Y) × Z) :=
  ((Layout.atom a X).prod (Layout.atom b Y)).prod (Layout.atom c Z)

def entries (M : Z → Mat X Y) (x : (X × Y) × Z) : ℂ :=
  M x.2 x.1.1 x.1.2

lemma face_width (a b c : Plane) (X Y Z : Type) :
    Width (face a b c X Y Z).supp (perim3 a b c) := by
  refine (width_triangle a b c).subset ?_
  rintro s ⟨x,y,h⟩
  by_contra hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  exact h ⟨⟨fun e => (hs.1 e).elim, fun e => (hs.2.1 e).elim⟩,
    fun e => (hs.2.2 e).elim⟩

structure Triangle (a b c : Plane) (x : ℝ) : Prop where
  left : dist a c = 1
  right : dist b c = 1
  base : dist a b = 2*x
  pos : 0 ≤ x
  small : x ≤ 1

lemma Triangle.width {x : ℝ} (h : Triangle a b c x) :
    perim3 a b c = 1+x := by
  rw [perim3, h.base, h.right, dist_comm c, h.left]
  ring

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical ComplexConjugate
namespace ApproxStabilizerRank.PlaneProof

variable {V W U H : Type}
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable [AddCommGroup U] [Module F U] [AddCommGroup H] [Module F H]

abbrev Dual (V : Type) [AddCommGroup V] [Module F V] := V →ₗ[F] F

@[simp] lemma sign_nonzero (t : F) : signF t ≠ 0 := by
  rcases two_cases t with rfl|rfl <;> simp
@[simp] lemma sign_star (t : F) : star (signF t) = signF t := by
  rcases two_cases t with rfl|rfl <;> simp
@[simp] lemma sign_abs (t : F) : ‖signF t‖ = 1 := by
  rcases two_cases t with rfl|rfl <;> simp

def cat (l : Dual V) (r : Dual W) : Dual (V × W) :=
  l.coprod r

@[simp] lemma cat_apply (l : Dual V) (r : Dual W) (x : V × W) :
    cat l r x = l x.1 + r x.2 := rfl

/-- A projective translation symmetry need not have trivial phase. -/
def Symmetry (f : V → ℂ) (u : V) (l : Dual V) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ x, f (x + u) = c * signF (l x) * f x

def AffinePhase (f : V → ℂ) : Prop :=
  ∀ x u, f x ≠ 0 → f (x + u) ≠ 0 → ∃ l, Symmetry f u l

lemma Symmetry.zero (f : V → ℂ) : Symmetry f 0 0 :=
  ⟨1, one_ne_zero, fun x => by simp⟩

lemma sign_orthogonal [Fintype V] (l : Dual V) (h : l ≠ 0) :
    (∑ x, signF (l x)) = 0 := by
  obtain ⟨v,hv⟩ : ∃ v, l v = 1 := by
    by_contra! hn
    exact h (LinearMap.ext fun x => (two_cases _).resolve_right (hn x))
  have hh := Equiv.sum_comp (Equiv.addRight v) fun x => signF (l x)
  simp only [Equiv.coe_addRight, map_add, sign_add, hv, sign_one, mul_neg_one,
    Finset.sum_neg_distrib] at hh
  linear_combination -hh / 2

lemma sign_orthogonal' [Fintype H] (p : H → Dual V)
    (lin : ∀ a b, p (a+b) = p a + p b)
    (sep : ∀ x : V, x ≠ 0 → ∃ a, p a x = 1) (x : V) :
    (∑ a, signF (p a x)) = if x = 0 then (Fintype.card H : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  obtain ⟨v,hv⟩ := sep x h
  have hh := Equiv.sum_comp (Equiv.addRight v) fun a => signF (p a x)
  simp only [Equiv.coe_addRight, lin, LinearMap.add_apply, sign_add, hv, sign_one,
    mul_neg_one, Finset.sum_neg_distrib] at hh
  linear_combination -hh / 2

variable [Fintype V]

def corr (f : V → ℂ) (u : V) (l : Dual V) : ℂ :=
  ∑ x, star (f x) * f (x + u) * signF (l x)

def Flat (f : V → ℂ) : Prop :=
  ∀ u l, corr f u l ≠ 0 → Symmetry f u l


lemma has_character {f : V → ℂ} {v : V} (h : f v ≠ 0) :
    ∃ l : Dual V, (∑ x, f x * signF (l x)) ≠ 0 := by
  letI : Fintype (Dual V) := Fintype.ofInjective (fun l : Dual V => ⇑l) DFunLike.coe_injective
  have horth := sign_orthogonal' (H := Dual V) (fun a => a)
    (fun _ _ => rfl) (fun _ hx => Module.Projective.exists_dual_eq_one F hx)
  by_contra! hn
  have hs : (∑ l : Dual V, (∑ x, f x * signF (l x)) * signF (l v)) = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [hn, zero_mul]
  simp_rw [Finset.sum_mul, mul_assoc, ← sign_add, ← map_add] at hs
  rw [Finset.sum_comm] at hs
  simp_rw [← Finset.mul_sum, horth] at hs
  have hx (x : V) : x + v = 0 ↔ x = v :=
    ⟨fun he => add_right_cancel (he.trans (double_zero v).symm),
      fun e => e ▸ double_zero _⟩
  simp [hx, h, Fintype.card_ne_zero] at hs

lemma Flat.affine {f : V → ℂ} (hf : Flat f) : AffinePhase f := by
  intro x u hx hu
  obtain ⟨l,hl⟩ := has_character (v := x) (f := fun v => star (f v) * f (v+u))
    (mul_ne_zero (star_ne_zero.mpr hx) hu)
  exact ⟨l,hf u l hl⟩

lemma phase_norm {c : ℂ} {x u : V} {l : Dual V} {f : V → ℂ} (hx : f x ≠ 0)
    (h : ∀ x, f (x+u) = c * signF (l x) * f x) : ‖c‖ = 1 := by
  have hh : f x = c * signF (l (x+u)) * (c * signF (l x) * f x) := by
    calc
      _ = f ((x+u)+u) := by rw [add_assoc, double_zero, add_zero]
      _ = _ := by rw [h (x+u), h x]
  have he := congrArg norm hh
  simp only [norm_mul, sign_abs, mul_one, ← mul_assoc] at he
  have hs : 1 = ‖c‖ * ‖c‖ := mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)
    ((one_mul _).trans he)
  nlinarith [norm_nonneg c]

lemma sym_norm {f : V → ℂ} {u : V} {l : Dual V} (h : Symmetry f u l) (x : V) :
    ‖f (x+u)‖ = ‖f x‖ := by
  obtain ⟨c,_,hc⟩ := h
  by_cases hx : f x = 0
  · rw [hc, hx, mul_zero]
  rw [hc, norm_mul, norm_mul, sign_abs, phase_norm hx hc, mul_one, one_mul]

lemma star_prod (x : ℂ) : star x * x = (‖x‖ : ℂ)^2 := by
  rw [mul_comm, ← Complex.ofReal_pow, Complex.sq_norm]
  exact Complex.mul_conj _

def moment (f : V → ℂ) (l : Dual V) : ℂ := ∑ x, (‖f x‖ : ℂ)^2 * signF (l x)
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical ComplexConjugate
open Matrix StabilizerRank
namespace ApproxStabilizerRank.PlaneProof

abbrev E (I : Type) := I → F
abbrev Word (n : ℕ) := E (Fin n)

variable {I J : Type} [Fintype I] [Fintype J]
variable {n : ℕ}

def dotF (x : E I) : Dual (E I) where
  toFun y := ∑ i, x i * y i
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a y := by simp [Finset.mul_sum, mul_left_comm]

lemma dot_def (x y : E I) : dotF x y = ∑ i, x i * y i := rfl
lemma dot_comm (x y : E I) : dotF x y = dotF y x := by simp [dot_def, mul_comm]
@[simp] lemma dot_zero : dotF (0 : E I) = 0 := by ext; simp [dot_def]
@[simp] lemma dot_add (x y : E I) : dotF (x+y) = dotF x + dotF y := by
  apply LinearMap.ext
  intro z
  rw [dot_comm, map_add, dot_comm z x, dot_comm z y, LinearMap.add_apply]

def dotLin : E I →ₗ[F] Dual (E I) where
  toFun := dotF
  map_add' := dot_add
  map_smul' a x := by rcases two_cases a with rfl|rfl <;> simp

def singleF (i : I) : E I := fun j => if i = j then 1 else 0

@[simp] lemma dot_single (x : E I) (i : I) : dotF (singleF i) x = x i := by
  simp [dot_def, singleF, ite_mul]

lemma dot_injective : Function.Injective (dotF (I := I)) := by
  intro a b h
  funext i
  rw [← dot_single a i, ← dot_single b i, dot_comm, h, dot_comm]

lemma dot_surjective (l : Dual (E I)) : ∃ y, l = dotF y := by
  refine ⟨fun i => l (singleF i), ?_⟩
  apply LinearMap.ext
  intro x
  have he : ∑ i, x i • singleF i = x := by
    funext j
    simp [Finset.sum_apply, singleF, mul_ite]
  conv_lhs => rw [← he]
  simp [dot_def, map_sum, mul_comm]

lemma word_card (n : ℕ) : Fintype.card (Word n) = 2^n := by
  simp [Word,E,F,Fintype.card_fun,ZMod.card]

def asBool : F ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv x := by rcases two_cases x with rfl|rfl <;> simp
  right_inv b := by cases b <;> simp

def asBits (n : ℕ) : Word n ≃ Bits n := Equiv.arrowCongr (Equiv.refl _) asBool

@[simp] lemma asBits_apply (x : Word n) (i : Fin n) : asBits n x i = asBool (x i) := rfl
@[simp] lemma asBool_zero : asBool 0 = false := by decide
@[simp] lemma asBool_one : asBool 1 = true := by decide
lemma asBool_add (x y : F) : asBool (x+y) = xor (asBool x) (asBool y) := by
  revert x y
  decide
lemma asBits_add (x y : Word n) :
    asBits n (x+y) = (fun i => xor (asBits n x i) (asBits n y i)) :=
  funext fun i => asBool_add _ _

lemma sign_sum (g : I → F) : signF (∑ i, g i) = ∏ i, signF (g i) := by
  suffices h : ∀ s : Finset I, signF (∑ i ∈ s, g i) = ∏ i ∈ s, signF (g i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, sign_add, ih, Finset.prod_insert hi]

lemma pauli_sign (b x : Word n) :
    (-1 : ℂ) ^ (Finset.univ.filter (fun i => asBits n b i && asBits n x i)).card =
      signF (dotF b x) := by
  rw [← Finset.prod_const, Finset.prod_filter, dot_def, sign_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases two_cases (b i) with h|h <;> rcases two_cases (x i) with hx|hx <;> simp [h,hx]

lemma pauli_move (s : QState n) (a b x : Word n) :
    (pauliMatrix (asBits n a) (asBits n b) *ᵥ s) (asBits n (x+a)) =
      signF (dotF b x) * s (asBits n x) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (asBits n)]
  simp only [pauliMatrix, Matrix.of_apply, ← asBits_add, Equiv.apply_eq_iff_eq, add_comm a,
    add_left_inj, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, pauli_sign]


lemma cliff_pullback {U : Sq (Bits n)} (hu : IsCliffordUnitary U) (a b : Bits n) :
    star U * pauliMatrix a b * U ∈ pauliGroupSet n := by
  have hf : (pauliGroupSet n).Finite := by
    apply (Set.finite_range (fun t : Fin 4 × Bits n × Bits n =>
      Complex.I ^ t.1.val • pauliMatrix t.2.1 t.2.2)).subset
    rintro _ ⟨d,x,z,rfl⟩
    exact ⟨(d,x,z),rfl⟩
  let f : Sq (Bits n) → Sq (Bits n) := fun P => U * P * star U
  have he (Q : Sq (Bits n)) : star U * f Q * U = Q := by
    unfold f
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hu.1,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hu.1, Matrix.mul_one]
  have hb : Set.BijOn f (pauliGroupSet n) (pauliGroupSet n) := by
    apply (hf.injOn_iff_bijOn_of_mapsTo (fun Q hQ => hu.2 Q hQ)).mp
    intro Q _ R _ h
    exact (he Q).symm.trans ((congrArg (fun X => star U * X * U) h).trans (he R))
  have ha : pauliMatrix a b ∈ pauliGroupSet n := ⟨0,a,b,by simp⟩
  obtain ⟨Q, hQ, h⟩ := hb.surjOn ha
  rwa [← h, he]

lemma eigen_of_stab {s : QState n} (hs : IsStabilizerState s) (a b : Bits n)
    (h : star s ⬝ᵥ (pauliMatrix a b *ᵥ s) ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ pauliMatrix a b *ᵥ s = c • s := by
  obtain ⟨U,hu,rfl⟩ := hs
  obtain ⟨c,w,z,he⟩ := cliff_pullback hu a b
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose, he] at h
  have hw : w = (fun _ => false) := by
    by_contra hn
    have hn' := Ne.symm hn
    apply h
    simp [dotProduct, Matrix.mulVec, zeroState, ite_mul, mul_ite, apply_ite star,
      pauliMatrix, hn', hn]
  refine ⟨Complex.I ^ c.val, pow_ne_zero _ Complex.I_ne_zero, ?_⟩
  have hid : (star U * pauliMatrix a b * U) *ᵥ zeroState n =
      Complex.I ^ c.val • zeroState n := by
    rw [he, Matrix.smul_mulVec, hw]
    congr 1
    funext x
    simp [Matrix.mulVec, dotProduct, zeroState, mul_ite, pauliMatrix]
  have he' := congrArg (fun u => U *ᵥ u) hid
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hu.1, Matrix.one_mul,
    ← Matrix.mulVec_mulVec] at he'
  exact he'

lemma stab_affine {s : QState n} (hs : IsStabilizerState s) :
    AffinePhase (fun x => s (asBits n x)) := by
  apply Flat.affine
  intro a l h
  obtain ⟨b,rfl⟩ := dot_surjective l
  have he : star s ⬝ᵥ (pauliMatrix (asBits n a) (asBits n b) *ᵥ s) =
      star (corr (fun x => s (asBits n x)) a (dotF b)) := by
    rw [dotProduct, ← Equiv.sum_comp (asBits n), ← Equiv.sum_comp (Equiv.addRight a),
      corr, star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, Pi.star_apply, pauli_move, star_mul, sign_star, star_star]
    ring
  obtain ⟨c,hc,hc'⟩ := eigen_of_stab hs _ _ (he ▸ star_ne_zero.mpr h)
  refine ⟨c⁻¹, inv_ne_zero hc, fun x => ?_⟩
  have hh := congrFun hc' (asBits n (x+a))
  rw [pauli_move, Pi.smul_apply, smul_eq_mul] at hh
  dsimp only
  rw [mul_assoc, hh, inv_mul_cancel_left₀ hc]


end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open Matrix
open scoped BigOperators Classical ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor

namespace ApproxStabilizerRank.PlaneProof

variable {H I : Type} [Fintype H] [Fintype I]

abbrev Labels (I : Type) := E I × E I
abbrev Input (H I : Type) := E H × Labels I

def bell (z : Labels I) (x y : E I) : ℂ :=
  if x + z.1 = y then signF (dotF z.2 x) else 0

def slices (f : Input H I → ℂ) (z : Labels I) : Mat (E H × E I) (E I) :=
  Matrix.of fun x y => f (x.1,z) * bell z x.2 y

def iph (t : F) : ℂ := Complex.I ^ t.val
@[simp] lemma iph_zero : iph 0 = 1 := by simp [iph]
@[simp] lemma iph_ne (t : F) : iph t ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
lemma iph_sq (t : F) : iph t * iph t = signF t := by
  rcases two_cases t with rfl|rfl <;> simp [iph, show (1 : F).val = 1 by decide]

end ApproxStabilizerRank.PlaneProof
end

open OAI.NumberTheory.Transcendence.Tensor
open StabilizerRank
open scoped Classical BigOperators

noncomputable section
namespace ApproxStabilizerRank.PlaneProof
variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {n : ℕ}

def gather (L : (Input H I × E J) →ₗ[F] Word n) (v : QState n) (z : Input H I) : ℂ :=
  ∑ w, v (asBits n (L (z,w)))

lemma bits_E (I : Type) [Fintype I] : bits (E I) = Fintype.card I := by
  rw [bits_eq]
  simp [E,F,Fintype.card_fun,ZMod.card,Real.logb_pow]

end ApproxStabilizerRank.PlaneProof
end

open StabilizerRank
open scoped BigOperators Matrix
noncomputable section

namespace MagicAverage

variable {n k N : ℕ}

abbrev Op (n : ℕ) := Matrix (Bits n) (Bits n) ℂ
lemma prod_eq_ite {ι α : Type} [Fintype ι] [DecidableEq α] (x y : ι → α) (f : ι → ℂ) :
    (∏ i, if x i = y i then f i else 0) = if x = y then ∏ i, f i else 0 := by
  by_cases h : x = y
  · simp [h]
  rw [if_neg h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def bitP (a b x y : Bool) : ℂ :=
  if x = xor a y then (if b && y then -1 else 1) else 0

lemma pauli_prod (a b x y : Bits n) :
    pauliMatrix a b x y = ∏ i, bitP (a i) (b i) (x i) (y i) := by
  unfold bitP
  rw [prod_eq_ite x (fun i => xor (a i) (y i)) (fun i => if b i && y i then -1 else 1)]
  simp only [pauliMatrix, Matrix.of_apply, ← Finset.prod_filter, Finset.prod_const]

def ω : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) / 4)

lemma ω_sq : ω ^ 2 = Complex.I := by
  unfold ω
  rw [sq, ← Complex.exp_add]
  convert Complex.exp_pi_div_two_mul_I using 2
  ring

lemma norm_ω : ‖ω‖ = 1 := by
  simp [ω, Complex.norm_exp, Complex.div_ofReal_re]

def bitT (x : Bool) : ℂ := (if x then ω else 1) / (Real.sqrt 2 : ℂ)

def T (n : ℕ) : QState n := fun x => ∏ i, bitT (x i)

def shift (b : Bits n) : Bits n ≃ Bits n where
  toFun x := fun i => xor (b i) (x i)
  invFun x := fun i => xor (b i) (x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

lemma shift_twice (b x : Bits n) : shift b (shift b x) = x := (shift b).symm_apply_apply x

lemma shift_comm (b x : Bits n) : shift b x = shift x b := by
  funext i
  exact Bool.xor_comm _ _

lemma shift_eq (b x y : Bits n) : y = shift b x ↔ x = shift b y := by
  constructor <;> rintro rfl <;> exact (shift_twice _ _).symm

def w (b x : Bool) : ℂ := if b then (if x then ω else -Complex.I * ω) else 1

lemma norm_w (b x : Bool) : ‖w b x‖ = 1 := by
  cases b <;> cases x <;> simp [w, norm_ω]

lemma w_bitT (b x : Bool) : w b x * bitT (xor b x) = bitT x := by
  cases b <;> cases x <;> simp [w, bitT]
  rw [← mul_div_assoc, mul_assoc, ← sq, ω_sq, Complex.I_mul_I, neg_div, neg_neg, one_div]
  rw [div_eq_mul_inv]

def rotPow (b a z : Bool) : ℕ :=
  if b then (if a then 1 else 0) + (if z then 2 else 0) else 0

lemma w_pauli (b a z x y : Bool) :
    w b x * bitP a z (xor b x) y = Complex.I ^ rotPow b a z *
      (bitP a (xor z (b && a)) x (xor b y) * w b (xor b y)) := by
  cases b <;> cases a <;> cases z <;> cases x <;> cases y <;>
    norm_num [w, bitP, rotPow, pow_succ, ← mul_assoc, Complex.I_mul_I]

def weight (b x : Bits n) : ℂ := ∏ i, w (b i) (x i)

lemma norm_weight (b x : Bits n) : ‖weight b x‖ = 1 := by
  simp [weight, norm_prod, norm_w]

lemma weight_T (b x : Bits n) : weight b x * T n (shift b x) = T n x := by
  unfold weight T
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => w_bitT (b i) (x i))

def rot (b : Bits n) : Op n := Matrix.of fun x y =>
  if y = shift b x then weight b x else 0

lemma rot_mul (b : Bits n) (A : Op n) (x y : Bits n) :
    (rot b * A) x y = weight b x * A (shift b x) y := by
  simp [Matrix.mul_apply, rot, ite_mul]

lemma mul_rot (b : Bits n) (A : Op n) (x y : Bits n) :
    (A * rot b) x y = A x (shift b y) * weight b (shift b y) := by
  simp only [Matrix.mul_apply, rot, Matrix.of_apply, shift_eq b _ y, mul_ite, mul_zero]
  simp

lemma rot_vec (b : Bits n) (v : QState n) (x : Bits n) :
    (rot b *ᵥ v) x = weight b x * v (shift b x) := by
  simp [Matrix.mulVec, dotProduct, rot, ite_mul]

lemma rot_unitary (b : Bits n) : rot b * star (rot b) = 1 := by
  ext x y
  rw [rot_mul, Matrix.star_apply, Matrix.one_apply]
  change weight b x * star (if shift b x = shift b y then weight b y else 0) = _
  by_cases h : x = y
  · subst y
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_weight]
  · simp [h]

lemma cliff_rot (b : Bits n) : IsCliffordUnitary (rot b) := by
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr (rot_unitary b), ?_⟩
  rintro P ⟨c, a, z, rfl⟩
  let z' : Bits n := fun i => xor (z i) (b i && a i)
  let e := ∑ i, rotPow (b i) (a i) (z i)
  have h : rot b * pauliMatrix a z = Complex.I ^ e • (pauliMatrix a z' * rot b) := by
    ext x y
    rw [rot_mul, Matrix.smul_apply, smul_eq_mul, mul_rot, pauli_prod, pauli_prod]
    unfold weight e
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => w_pauli (b i) (a i) (z i) (x i) (y i))
  refine ⟨⟨(c.val + e) % 4, Nat.mod_lt _ (by decide)⟩, a, z', ?_⟩
  rw [Matrix.mul_smul, h, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
    rot_unitary, Matrix.mul_one, smul_smul, ← pow_add, Complex.I_pow_eq_pow_mod]


-- Rank bookkeeping with actual decompositions, including the zero vector.
def Dec (v : QState n) (r : ℕ) : Prop :=
  ∃ (c : Fin r → ℂ) (s : Fin r → QState n), (∀ j, IsStabilizerState (s j)) ∧
    ∀ x, v x = ∑ j, c j * s j x

lemma dec_index {ι : Type} [Fintype ι] (v : QState n) (c : ι → ℂ) (s : ι → QState n)
    (hs : ∀ j, IsStabilizerState (s j)) (he : ∀ x, v x = ∑ j, c j * s j x) :
    Dec v (Fintype.card ι) := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨c ∘ e, s ∘ e, fun j => hs _, fun x =>
    (he x).trans (e.sum_comp (fun i => c i * s i x)).symm⟩

lemma dec_rank (v : QState n) : Dec v (stabRank v) := by
  have h : Dec v (Fintype.card (Bits n)) := by
    apply dec_index v (fun b => v b / weight b b) (fun b => rot b *ᵥ zeroState n)
    · exact fun b => ⟨rot b, cliff_rot b, rfl⟩
    · intro x
      have hz (b : Bits n) : shift b x = (fun _ => false) ↔ x = b := by
        rw [eq_comm, shift_eq, show shift b (fun _ => false) = b by
          funext i; change xor (b i) false = _; simp]
      have hw : weight x x ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_weight]; norm_num)
      simp only [rot_vec, zeroState, hz, mul_ite, mul_one, mul_zero]
      simp [hw]
  exact Nat.sInf_mem (s := {r : ℕ | Dec v r}) ⟨_, h⟩

lemma Dec.rank_le {v : QState n} {r : ℕ} (h : Dec v r) : stabRank v ≤ r :=
  Nat.sInf_le (s := {l : ℕ | Dec v l}) h

lemma Dec.scale {v : QState n} {r : ℕ} (h : Dec v r) (a : ℂ) :
    Dec (fun x => a * v x) r := by
  obtain ⟨c, s, hs, he⟩ := h
  refine ⟨fun j => a * c j, s, hs, fun x => ?_⟩
  simp only [he, Finset.mul_sum, mul_assoc]

lemma Dec.rotate {v : QState n} {r : ℕ} (h : Dec v r) (b : Bits n) :
    Dec (rot b *ᵥ v) r := by
  obtain ⟨c, s, hs, he⟩ := h
  refine ⟨c, fun j => rot b *ᵥ s j, ?_, ?_⟩
  · intro j
    obtain ⟨A, hA, hj⟩ := hs j
    refine ⟨rot b * A, ⟨mul_mem (cliff_rot b).1 hA.1, ?_⟩, ?_⟩
    · intro P hP
      have ht := (cliff_rot b).2 _ (hA.2 P hP)
      simpa only [star_mul, Matrix.mul_assoc] using ht
    · simp only [hj, Matrix.mulVec_mulVec]
  · intro x
    simp only [rot_vec, he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring


end MagicAverage
end

noncomputable section
open Filter Topology
open scoped BigOperators Classical ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor

namespace ApproxStabilizerRank.PlaneProof

/-- Gaussian rational entries. -/
def Gauss (c : ℂ) := (∃ a : ℚ, c.re = a) ∧ (∃ b : ℚ, c.im = b)
namespace Gauss
variable {x y : ℂ}
lemma zero : Gauss 0 := ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
lemma one : Gauss 1 := ⟨⟨1,by simp⟩,⟨0,by simp⟩⟩
lemma I : Gauss Complex.I := ⟨⟨0,by simp⟩,⟨1,by simp⟩⟩
lemma add (h : Gauss x) (k : Gauss y) : Gauss (x+y) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := k
  exact ⟨⟨a+c,by simp [ha,hc]⟩,⟨b+d,by simp [hb,hd]⟩⟩
lemma mul (h : Gauss x) (k : Gauss y) : Gauss (x*y) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := k
  exact ⟨⟨a*c-b*d,by simp [Complex.mul_re,ha,hb,hc,hd]⟩,
    ⟨a*d+b*c,by simp [Complex.mul_im,ha,hb,hc,hd]⟩⟩
lemma neg (h : Gauss x) : Gauss (-x) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  exact ⟨⟨-a,by simp [ha]⟩,⟨-b,by simp [hb]⟩⟩
lemma star_mem (h : Gauss x) : Gauss (star x) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  exact ⟨⟨a,by simp [ha]⟩,⟨-b,by simp [hb]⟩⟩
lemma ite (p : Prop) [Decidable p] (h : Gauss x) (k : Gauss y) :
    Gauss (if p then x else y) := by split <;> assumption
lemma sum {J : Type} [Fintype J] {f : J → ℂ} (h : ∀ i, Gauss (f i)) :
    Gauss (∑ i, f i) := by
  suffices hx : ∀ s : Finset J, Gauss (∑ i ∈ s, f i) from hx _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih
lemma prod {J : Type} [Fintype J] {f : J → ℂ} (h : ∀ i, Gauss (f i)) :
    Gauss (∏ i, f i) := by
  suffices hx : ∀ s : Finset J, Gauss (∏ i ∈ s, f i) from hx _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

lemma dense (c : ℂ) : ∃ q : ℕ → ℂ, (∀ n, Gauss (q n)) ∧ Tendsto q atTop (𝓝 c) := by
  obtain ⟨a,_,_,ha⟩ := Real.exists_seq_rat_strictMono_tendsto c.re
  obtain ⟨b,_,_,hb⟩ := Real.exists_seq_rat_strictMono_tendsto c.im
  refine ⟨fun n => ((a n : ℝ) : ℂ) + ((b n : ℝ) : ℂ)*Complex.I,
    fun n => ⟨⟨a n,by simp⟩, ⟨b n,by simp⟩⟩, ?_⟩
  simpa only [Function.comp_def, Complex.re_add_im] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp ha).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hb).mul_const Complex.I)
end Gauss


variable {X Y I : Type} {L : Layout Plane X} {M : Layout Plane Y}
  {T T' : X → ℂ} {p q w : ℝ}

lemma gauss_re [Fintype X] (h : ∀ x, Gauss (T x)) :
    ∃ d : ℕ, 0 < d ∧ ∀ x, ∃ z : ℤ, (d:ℝ) * (T x).re = z := by
  choose f hf using fun x => (h x).1
  refine ⟨∏ x, (f x).den, Finset.prod_pos (fun x _ => (f x).den_pos), fun x => ?_⟩
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun y => (f y).den) (Finset.mem_univ x)
  refine ⟨(f x).num * k, ?_⟩
  rw [hk, hf, Rat.cast_def]
  have hp : ((f x).den : ℝ) ≠ 0 := by exact_mod_cast (f x).den_pos.ne'
  push_cast
  field_simp

lemma supply_star (h : Supply L T p) : Supply L (star T) p := by
  obtain ⟨W,c,hr⟩ := h
  refine ⟨W,c,?_⟩
  rw [Layout.res_iff] at hr ⊢
  obtain ⟨f,hf,he⟩ := hr
  refine ⟨_,hf.hom (starRingEnd ℂ),fun x => ?_⟩
  rw [Pi.star_apply, he, star_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hw : star (W.tensor ℂ z) = W.tensor ℂ z := by
    simp [Wires.tensor, tpi, wire, apply_ite star]
  rw [star_mul, hw, mul_comm]
  rfl

lemma tp_star' (h : TP L T p) : TP L (star T) p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  obtain ⟨J,_,V,hc,hp,he⟩ := hn
  refine ⟨J, inferInstance, fun j => star (V j), hc, fun j => supply_star (hp j), ?_⟩
  have e : tpow (star T) n = star (tpow T n) := by
    funext x
    simp [tpow_apply]
  rw [e, he, star_sum]

lemma tp_plus [Finite X] (h : TP L T p) (g : TP L T' q) (hw : Width L.supp w) :
    TP L (T + T') (max p q + w) := by
  let f := fun b : Bool => if b then T else T'
  have hm (b : Bool) : TP L (f b) (max p q) := by
    cases b
    · exact g.mono (le_max_right _ _)
    · exact h.mono (le_max_left _ _)
  have ha := TP.sum hw hm
  rw [bits_bool,mul_one] at ha
  exact ha.congr fun x => by simp [Fintype.sum_bool,f]

/-- Approximation at fixed price by Gaussian rational tensors. -/
def GridPrice (L : Layout Plane X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∃ v : ℕ → X → ℂ, (∀ n, TP L (v n) p) ∧ (∀ n x, Gauss (v n x)) ∧
    ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (T x))

namespace GridPrice

lemma of_tp (hp : TP L T p) (hg : ∀ x, Gauss (T x)) : GridPrice L T p :=
  ⟨fun _ => T, fun _ => hp, fun _ => hg, fun _ => tendsto_const_nhds⟩

lemma zero (L : Layout Plane X) (p : ℝ) : GridPrice L 0 p :=
  of_tp (TP.zero L p) (fun _ => Gauss.zero)

lemma mono (h : GridPrice L T p) (hp : p ≤ q) : GridPrice L T q := by
  obtain ⟨V,hp',hg,ht⟩ := h
  exact ⟨V,fun n => (hp' n).mono hp,hg,ht⟩

lemma congr (h : GridPrice L T p) (e : ∀ x, T x = T' x) : GridPrice L T' p :=
  funext e ▸ h

lemma bar (h : GridPrice L T p) : GridPrice L (star T) p := by
  obtain ⟨V,hp,hg,ht⟩ := h
  exact ⟨fun n => star (V n),fun n => tp_star' (hp n),fun n x => (hg n x).star_mem,
    fun x => (ht x).star⟩

lemma smul [Finite X] (h : GridPrice L T p) (c : ℂ) : GridPrice L (c • T) p := by
  obtain ⟨V,hp,hg,ht⟩ := h
  obtain ⟨r,hr,hs⟩ := Gauss.dense c
  exact ⟨fun n => r n • V n, fun n => (hp n).smul _,fun n x => (hr n).mul (hg n x),
    fun x => hs.mul (ht x)⟩

lemma minus [Finite X] (h : GridPrice L T p) (g : GridPrice L T' q)
    (hw : Width L.supp w) : GridPrice L (T - T') (max p q + w) := by
  obtain ⟨V,hp,hg,ht⟩ := h
  obtain ⟨W,hq,hk,ht'⟩ := g
  refine ⟨fun n => V n - W n, fun n => ?_, fun n x => ?_, fun x => (ht x).sub (ht' x)⟩
  · dsimp only
    rw [sub_eq_add_neg, ← neg_one_smul ℂ]
    exact tp_plus (hp n) ((hq n).smul _) hw
  · dsimp only
    rw [Pi.sub_apply, sub_eq_add_neg]
    exact (hg n x).add (hk n x).neg

lemma sum [Finite X] [Fintype I] {V : I → X → ℂ} (hw : Width L.supp w)
    (h : ∀ i, GridPrice L (V i) p) :
    GridPrice L (fun x => ∑ i, V i x) (p + w * bits I) := by
  choose A ha hg ht using h
  refine ⟨fun n x => ∑ i, A i n x,fun n => TP.sum hw (fun i => ha i n),
    fun n x => Gauss.sum (fun i => hg i n x), fun x => ?_⟩
  exact tendsto_finset_sum _ (fun i _ => ht i x)


lemma tmul [Finite X] [Finite Y] {U : Y → ℂ}
    (h : GridPrice L T p) (g : GridPrice M U q) :
    GridPrice (L.prod M) (OAI.NumberTheory.Transcendence.Tensor.tmul T U) (p+q) := by
  obtain ⟨V,hp,hg,ht⟩ := h
  obtain ⟨W,hq,hk,ht'⟩ := g
  exact ⟨fun n => OAI.NumberTheory.Transcendence.Tensor.tmul (V n) (W n),fun n => (hp n).tmul (hq n),
    fun n x => (hg n x.1).mul (hk n x.2),fun x => (ht x.1).mul (ht' x.2)⟩

lemma pull [Finite X] (h : GridPrice L T p) {f : Y → X} (hf : M.Local L f) :
    GridPrice M (fun y => T (f y)) p := by
  obtain ⟨V,hp,hg,ht⟩ := h
  exact ⟨fun n y => V n (f y),fun n => (hp n).pull hf,fun n y => hg n (f y),
    fun y => ht (f y)⟩

lemma res [Fintype X] (h : GridPrice L T p) {U : Y → ℂ} (f : X × Y → ℂ)
    (hf : (L.prod M).Pure f) (hg : ∀ z, Gauss (f z))
    (he : ∀ y, U y = ∑ x, T x * f (x,y)) : GridPrice M U p := by
  obtain ⟨V,hp,hv,ht⟩ := h
  refine ⟨fun n y => ∑ x, V n x * f (x,y),fun n => (hp n).res ?_,
    fun n y => Gauss.sum fun x => (hv n x).mul (hg _), fun y => ?_⟩
  · rw [Layout.res_iff]
    exact ⟨f,hf,fun _ => rfl⟩
  · rw [he]
    exact tendsto_finset_sum _ (fun i _ => (ht i).mul_const _)

end GridPrice
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open Filter Topology
open scoped BigOperators Classical ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Robust

namespace ApproxStabilizerRank.PlaneProof

variable {X : Type} [Fintype X] {L : Layout Plane X} {p : ℝ}
variable {b : Book}

lemma book_real (b : Book) (x : b.Index) :
    (((b.tensor x).re : ℝ) : ℂ) = b.tensor x := by
  have hr : star (b.tensor x) = b.tensor x := by
    simp [Book.tensor, tpi, Label.tensor, triple, apply_ite star]
  have ht := Complex.add_conj (b.tensor x)
  change b.tensor x + star (b.tensor x) = _ at ht
  rw [hr, Complex.ofReal_mul, Complex.ofReal_ofNat] at ht
  linear_combination -ht / 2

lemma real_cost {U : X → ℂ} (h : TP L U p) (hw : Width L.supp 100)
    (hg : ∀ x, Gauss (U x)) :
    ∃ V : X → ℂ, (∀ x, ∃ z : ℤ, V x = z) ∧
      (∃ a : ℂ, (fun x => ((U x).re : ℂ)) = a • V) ∧ TP L V (p+100) := by
  obtain ⟨d,hd,he⟩ := gauss_re hg
  let V : X → ℂ := fun x => d * ((U x).re : ℂ)
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨V,?_,⟨(d:ℂ)⁻¹,?_⟩,?_⟩
  · intro x
    obtain ⟨z,hz⟩ := he x
    exact ⟨z, by simpa [V] using congrArg Complex.ofReal hz⟩
  · funext x
    exact (inv_mul_cancel_left₀ hd' _).symm
  · have ha := tp_plus h (tp_star' h) hw
    rw [max_self] at ha
    apply (ha.smul ((d:ℂ)/2)).congr
    intro x
    rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.star_apply]
    change (d:ℂ)/2 * (U x + conj (U x)) = d * ((U x).re : ℂ)
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

lemma price_lower {U : b.Index → ℂ} (h : GridPrice b.layout U p)
    (hb : ∀ i (a : (b.lab i).A), a+a = 0)
    (hw : Width b.layout.supp 100)
    (he : 4 * ∑ x, ‖U x - b.tensor x‖^2 < ∑ x, ‖b.tensor x‖^2) :
    b.cost - 10100 < p := by
  obtain ⟨V,hp,hg,ht⟩ := h
  have hh : Tendsto (fun n => 4 * ∑ x, ‖V n x - b.tensor x‖^2)
      atTop (𝓝 (4 * ∑ x, ‖U x - b.tensor x‖^2)) := by
    exact (tendsto_finset_sum _ fun i _ => ((ht i).sub_const _).norm.pow 2).const_mul _
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds he)).exists
  obtain ⟨W,hi,⟨a,ha⟩,hw'⟩ := real_cost (hp n) hw (hg n)
  have herr : 4 * ∑ x, ‖((V n x).re : ℂ) - b.tensor x‖^2 ≤ ∑ x, ‖b.tensor x‖^2 := by
    refine le_trans ?_ (le_of_lt hn)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    calc
      _ = ‖((V n x - b.tensor x).re : ℂ)‖ := by
        rw [Complex.sub_re, Complex.ofReal_sub, book_real]
      _ ≤ _ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
  have hres := ATG.integral_label_bound (b:=b) (U := fun x => ((V n x).re : ℂ))
    hb hw herr hi a ha hw'
  linarith

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open Filter Topology
open scoped BigOperators Classical ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Robust
namespace ApproxStabilizerRank.PlaneProof

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {a b d e : Plane} {p : ℝ}

structure Corners where
  a : Plane
  b : Plane
  d : Plane
  e : Plane

namespace Corners
variable (r : Corners)

def layout (X Y : Type) : Layout Plane ((X × Y) × (X × Y)) :=
  ((Layout.atom r.a X).prod (Layout.atom r.b Y)).prod
    ((Layout.atom r.d X).prod (Layout.atom r.e Y))

def width : ℝ :=
  (dist r.a r.b + dist r.b r.d + dist r.d r.e + dist r.e r.a)/2

lemma width_four (a b c d : Plane) :
    Width ({a,b,c,d} : Set Plane) ((dist a b + dist b c + dist c d + dist d a)/2) := by
  refine ((width_polygon (n:=3) ![a,b,c,d]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,Fin.sum_univ_succ,add_assoc]

lemma width_layout (X Y : Type) :
    Width (r.layout X Y).supp r.width := by
  refine (width_four _ _ _ _).subset ?_
  rintro s ⟨x,y,h⟩
  by_contra hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  exact h ⟨⟨fun e => (hs.1 e).elim, fun e => (hs.2.1 e).elim⟩,
    fun e => (hs.2.2.1 e).elim,fun e => (hs.2.2.2 e).elim⟩

variable (X Y : Type) [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]

def book : Book where
  I := Bool
  lab := fun i => if i then
    { A := X, x := r.a, y := r.d, z := r.d }
    else { A := Y, x := r.b, y := r.e, z := r.e }

abbrev Trip (X : Type) := X × X × X
def box : (r.book X Y).Index ≃ (Trip X × Trip Y) where
  toFun z := (z true, z false)
  invFun z := fun i => match i with | true => z.1 | false => z.2
  left_inv z := by funext i; cases i <;> rfl
  right_inv z := rfl

lemma book_cost :
    (r.book X Y).cost = dist r.a r.d * bits X + dist r.b r.e * bits Y := by
  change (∑ i : Bool, ((r.book X Y).lab i).cost) = _
  rw [Fintype.sum_bool]
  simp [book, Label.cost, perim3, dist_comm r.d r.a,
    dist_comm r.e r.b]

lemma book_width (hw : r.width ≤ 100) :
    Width (r.book X Y).layout.supp 100 := by
  apply ((width_four r.a r.b r.d r.e).mono hw).subset
  rintro s ⟨x,y,h⟩
  by_contra hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  apply h
  intro i
  cases i
  · exact ⟨fun e => (hs.2.1 e).elim,fun e => (hs.2.2.2 e).elim,fun e => (hs.2.2.2 e).elim⟩
  · exact ⟨fun e => (hs.1 e).elim,fun e => (hs.2.2.1 e).elim,fun e => (hs.2.2.1 e).elim⟩

variable {X Y}
def forget (z : (r.book X Y).Index) : (X × Y) × (X × Y) :=
  (((r.box X Y z).1.1,(r.box X Y z).2.1),
   ((r.box X Y z).1.2.1,(r.box X Y z).2.2.1))

lemma local_forget (X Y : Type) [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y] :
    (r.book X Y).layout.Local (r.layout X Y) (r.forget (X:=X) (Y:=Y)) := by
  intro s z z' h
  exact ⟨⟨(h true).1,(h false).1⟩,(h true).2.1,(h false).2.1⟩


def duplicate (T : (X × Y) × (X × Y) → ℂ) (z : (r.book X Y).Index) : ℂ :=
  T (r.forget z) *
    (if (r.box X Y z).1.2.1 = (r.box X Y z).1.2.2 then 1 else 0) *
    (if (r.box X Y z).2.2.1 = (r.box X Y z).2.2.2 then 1 else 0)

def identity (X Y : Type) [Fintype X] [Fintype Y] (x : (X × Y) × (X × Y)) : ℂ :=
  if x.1 = x.2 then 1 else 0

lemma duplicate_price {T : (X × Y) × (X × Y) → ℂ} (h : GridPrice (r.layout X Y) T p) :
    GridPrice (r.book X Y).layout (r.duplicate T) p := by
  let A : (r.book X Y).Index → ℂ :=
    fun z => if (r.box X Y z).1.2.1 = (r.box X Y z).1.2.2 then 1 else 0
  let B : (r.book X Y).Index → ℂ :=
    fun z => if (r.box X Y z).2.2.1 = (r.box X Y z).2.2.2 then 1 else 0
  have ha : (r.book X Y).layout.At r.d A := by
    intro z w he
    have h1 : (r.box X Y z).1.2.1 = (r.box X Y w).1.2.1 := (he true).2.1 rfl
    have h2 : (r.box X Y z).1.2.2 = (r.box X Y w).1.2.2 := (he true).2.2 rfl
    unfold A
    rw [h1,h2]
  have hb : (r.book X Y).layout.At r.e B := by
    intro z w he
    have h1 : (r.box X Y z).2.2.1 = (r.box X Y w).2.2.1 := (he false).2.1 rfl
    have h2 : (r.box X Y z).2.2.2 = (r.box X Y w).2.2.2 := (he false).2.2 rfl
    unfold B
    rw [h1,h2]
  obtain ⟨V,hp,hg,ht⟩ := h.pull (r.local_forget X Y)
  refine ⟨fun n z => V n z * A z * B z, fun n => ?_,fun n z => ?_, fun z => ?_⟩
  · simpa only [add_zero] using ((hp n).mul ha.tp).mul hb.tp
  · exact ((hg n z).mul (Gauss.ite _ Gauss.one Gauss.zero)).mul (Gauss.ite _ Gauss.one Gauss.zero)
  · exact ((ht z).mul_const (A z)).mul_const (B z)

lemma duplicate_identity (X Y : Type) [Fintype X] [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] :
    r.duplicate (identity X Y) = (r.book X Y).tensor := by
  funext z
  have he : (r.book X Y).tensor z =
      triple X ℂ (r.box X Y z).1 * triple Y ℂ (r.box X Y z).2 := by
    change (∏ i : Bool, ((r.book X Y).lab i).tensor (z i)) = _
    rw [Fintype.prod_bool]
    rfl
  rw [he, duplicate, forget, identity]
  generalize r.box X Y z = T
  rcases T with ⟨⟨x,x',x''⟩,⟨y,y',y''⟩⟩
  simp only [Prod.mk.injEq, triple]
  split_ifs <;> simp_all <;> grind

lemma duplicate_dist (T U : (X × Y) × (X × Y) → ℂ) :
    (∑ z, ‖r.duplicate T z - r.duplicate U z‖^2) =
    ∑ z, ‖T z - U z‖^2 := by
  rw [← Equiv.sum_comp (r.box X Y).symm]
  simp only [duplicate, forget, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  simp only [mul_ite,mul_one,mul_zero]
  simp only [ite_sub_ite, sub_zero, sub_self, apply_ite norm, norm_zero, ite_pow, zero_pow,
    OfNat.ofNat_ne_zero, not_false_eq_true]
  simp

  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma duplicate_norm (T : (X × Y) × (X × Y) → ℂ) :
    (∑ z, ‖r.duplicate T z‖^2) = ∑ z, ‖T z‖^2 := by
  have hh : r.duplicate (0 : (X × Y) × (X × Y) → ℂ) = 0 := by
    funext x; simp [duplicate]
  simpa only [hh, Pi.zero_apply, sub_zero] using r.duplicate_dist T 0

lemma id_mass (X Y : Type) [Fintype X] [Fintype Y] :
    (∑ z, ‖identity X Y z‖^2) = (Fintype.card (X × Y) : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp [identity, apply_ite norm]

lemma lower {T : (X × Y) × (X × Y) → ℂ} (h : GridPrice (r.layout X Y) T p)
    (hx : ∀ x : X, x+x = 0) (hy : ∀ y : Y, y+y = 0)
    (hw : r.width ≤ 100)
    (he : 4 * ∑ z, ‖T z - identity X Y z‖^2 < (Fintype.card (X × Y) : ℝ)) :
    dist r.a r.d * bits X + dist r.b r.e * bits Y - 10100 < p := by
  rw [← r.book_cost]
  apply price_lower (r.duplicate_price h) _ (r.book_width X Y hw)
  · rw [← r.duplicate_identity, r.duplicate_dist, r.duplicate_norm, id_mass]
    exact he
  · intro i
    change ∀ v : ((r.book X Y).lab i).A, v + v = 0
    cases (show Bool from i)
    · exact hy
    · exact hx

end Corners

def frame : Corners where
  a := !₂[(3:ℝ)/5,4/5]
  b := !₂[(-3:ℝ)/5,4/5]
  d := !₂[(-3:ℝ)/5,-4/5]
  e := !₂[(3:ℝ)/5,-4/5]

lemma frame_metric :
    dist frame.a 0 = 1 ∧ dist frame.b 0 = 1 ∧ dist frame.d 0 = 1 ∧ dist frame.e 0 = 1 ∧
    dist frame.a frame.b = 6/5 ∧ dist frame.d frame.e = 6/5 ∧
    dist frame.a frame.d = 2 ∧ dist frame.b frame.e = 2 ∧
    dist frame.b frame.d = 8/5 ∧ dist frame.a frame.e = 8/5 := by
  norm_num [frame, EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ, Real.dist_eq, Real.sqrt_eq_iff_eq_sq]

lemma frame_width : frame.width = 14/5 := by
  obtain ⟨_,_,_,_,ab,de,_,_,bd,ae⟩ := frame_metric
  rw [Corners.width, ab, bd, de, dist_comm frame.e, ae]
  norm_num

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped Classical BigOperators ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor
open StabilizerRank
namespace ApproxStabilizerRank.PlaneProof
variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {n : ℕ}

lemma gauss_sign (t : F) : Gauss (signF t) := by
  rcases two_cases t with rfl|rfl
  · rw [sign_zero]; exact Gauss.one
  · rw [sign_one]; exact Gauss.one.neg

lemma gauss_root {c : ℂ} {t : F} (h : c * c = signF t) : Gauss c := by
  have h' : Gauss (iph t) := by
    rcases two_cases t with rfl | rfl
    · rw [iph_zero]; exact Gauss.one
    · change Gauss (Complex.I ^ (1 : ℕ)); rw [pow_one]; exact Gauss.I
  rw [← iph_sq, mul_self_eq_mul_self_iff] at h
  rcases h with rfl|rfl
  · exact h'
  · exact h'.neg

lemma stab_gauss {s : QState n} (h : IsStabilizerState s) :
    ∃ (d : ℂ) (u : QState n), (∀ i, s i = d * u i) ∧ MagicAverage.Dec u 1 ∧
      (∀ i, Gauss (u i)) := by
  have hd : MagicAverage.Dec s 1 := ⟨fun _ => 1,fun _ => s,fun _ => h, fun _ => by simp⟩
  by_cases hs : s = 0
  · exact ⟨1,s,fun _ => (one_mul _).symm,hd,fun i => hs.symm ▸ Gauss.zero⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
  obtain ⟨x,rfl⟩ := (asBits n).surjective i
  change s (asBits n x) ≠ 0 at hi
  refine ⟨s (asBits n x),_,fun j => (mul_inv_cancel_left₀ hi _).symm,
    hd.scale (s (asBits n x))⁻¹, ?_⟩
  intro j
  obtain ⟨y,rfl⟩ := (asBits n).surjective j
  obtain ⟨u,rfl⟩ := (Equiv.addLeft x).surjective y
  change Gauss ((s (asBits n x))⁻¹ * s (asBits n (x+u)))
  by_cases hy : s (asBits n (x+u)) = 0
  · rw [hy,mul_zero]; exact Gauss.zero
  obtain ⟨l,c,_,hc⟩ := stab_affine h x u hi hy
  have hx := hc (x+u)
  rw [add_assoc,double_zero,add_zero,hc x,map_add,sign_add] at hx
  have hc' : 1 = c * c * signF (l u) := by
    refine mul_right_cancel₀ hi ?_
    rw [one_mul]
    refine hx.trans ?_
    linear_combination c ^ 2 * signF (l u) * s (asBits n x) * (sign_sq (l x))
  dsimp only at hc
  simp only [hc x]
  rw [mul_left_comm, inv_mul_cancel₀ hi, mul_one]
  exact (gauss_root (mul_right_cancel₀ (sign_nonzero _) (hc'.symm.trans (sign_sq _).symm))).mul
    (gauss_sign _)


lemma grid_gather (v : QState n) (L : (Input H I × E J) →ₗ[F] Word n)
    {a b c : Plane} {r : ℝ} (ht : Triangle a b c r) :
    GridPrice (face a b c (E H × E I) (E I) (Labels I)) (entries (slices (gather L v)))
      (2 * (Fintype.card I : ℝ) + r * Fintype.card H + (1+r) * Real.logb 2 (stabRank v)) := by
  obtain ⟨d,u,hu,hv⟩ := MagicAverage.dec_rank v
  let B := face a b c (E H × E I) (E I) (Labels I)
  let V := fun k => entries (slices (fun z => d k * gather L (u k) z))
  have hp (k : Fin (stabRank v)) :
      GridPrice B (V k) (2 * (Fintype.card I : ℝ) + r * Fintype.card H) := by
    obtain ⟨t,w,hw,hd,hg⟩ := stab_gauss (hu k)
    have hh : GridPrice B (entries (slices (gather L w)))
        (2 * (Fintype.card I : ℝ) + r * Fintype.card H) := by
      apply GridPrice.of_tp
      · have h := ApproxStabilizerRank.bell_triangle_price H I J n w L a b c r ht.pos ht.small
          ht.left ht.right ht.base
        have hz : Real.logb 2 (stabRank w) = 0 := by
          have hle := hd.rank_le
          interval_cases hr : stabRank w <;> simp [Real.logb]
        rw [hz,mul_zero,add_zero] at h
        exact h
      · rintro ⟨⟨⟨i,x⟩,y⟩,z⟩
        exact (Gauss.sum (fun a : E J => hg (asBits n (L ((i,z),a))))).mul
          (Gauss.ite _ (gauss_sign _) Gauss.zero)
    refine (hh.smul (d k * t)).congr ?_
    rintro ⟨⟨⟨i,x⟩,y⟩,z⟩
    simp only [V, Pi.smul_apply,smul_eq_mul,entries,slices,Matrix.of_apply,gather,hw,
      ← Finset.mul_sum, mul_assoc]
  have hm := GridPrice.sum (face_width a b c (E H × E I) (E I) (Labels I)) hp
  rw [ht.width, bits_eq, Fintype.card_fin] at hm
  refine hm.congr ?_
  rintro ⟨⟨⟨i,x⟩,y⟩,z⟩
  simp only [V, entries, slices, Matrix.of_apply, gather, hv, ← Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (E J)))]
  simp only [Finset.mul_sum]


def joinFaces {X Y Z : Type} [Fintype Z] (f g : (X × Y) × Z → ℂ)
    (z : (X × Y) × (X × Y)) : ℂ := ∑ w, f (z.1,w) * star (g (z.2,w))

lemma grid_join {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {f g : (X × Y) × Z → ℂ} {p q : ℝ} (r : Corners) (c : Plane)
    (hf : GridPrice (face r.a r.b c X Y Z) f p)
    (hg : GridPrice (face r.d r.e c X Y Z) g q) :
    GridPrice (r.layout X Y) (joinFaces f g) (p+q) := by
  let D := (((X × Y) × Z) × ((X × Y) × Z)) × ((X × Y) × (X × Y))
  let L := ((face r.a r.b c X Y Z).prod (face r.d r.e c X Y Z)).prod (r.layout X Y)
  let ea : D → ℂ := fun x => if x.1.1.1.1 = x.2.1.1 then 1 else 0
  let eb : D → ℂ := fun x => if x.1.1.1.2 = x.2.1.2 then 1 else 0
  let ed : D → ℂ := fun x => if x.1.2.1.1 = x.2.2.1 then 1 else 0
  let ee : D → ℂ := fun x => if x.1.2.1.2 = x.2.2.2 then 1 else 0
  let ec : D → ℂ := fun x => if x.1.1.2 = x.1.2.2 then 1 else 0
  have ha : L.At r.a ea := by
    intro x y h; unfold ea; rw [h.1.1.1.1 rfl, h.2.1.1 rfl]
  have hb : L.At r.b eb := by
    intro x y h; unfold eb; rw [h.1.1.1.2 rfl, h.2.1.2 rfl]
  have hd : L.At r.d ed := by
    intro x y h; unfold ed; rw [h.1.2.1.1 rfl, h.2.2.1 rfl]
  have he : L.At r.e ee := by
    intro x y h; unfold ee; rw [h.1.2.1.2 rfl, h.2.2.2 rfl]
  have hc : L.At c ec := by
    intro x y h; unfold ec; rw [h.1.1.2 rfl, h.1.2.2 rfl]
  apply (hf.tmul hg.bar).res _ ((((ha.pure.mul hb.pure).mul hd.pure).mul he.pure).mul hc.pure)
  · intro x
    simp only [Pi.mul_apply,ea,eb,ec,ed,ee]
    repeat' first | apply Gauss.mul | apply Gauss.ite | exact Gauss.one | exact Gauss.zero
  · rintro ⟨⟨x,y⟩,u,v⟩
    simp [joinFaces,ea,eb,ec,ed,ee,tmul,Fintype.sum_prod_type, mul_ite, ite_mul]


end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped Classical BigOperators ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor
open StabilizerRank
namespace ApproxStabilizerRank.PlaneProof
variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {n : ℕ}
open Filter Topology

lemma GridPrice.resAny {X Y : Type} [Fintype X] {L : Layout Plane X} {M : Layout Plane Y}
    {T : X → ℂ} {p : ℝ} (h : GridPrice L T p) {U : Y → ℂ} (hr : L.Res T M U) :
    GridPrice M U p := by
  obtain ⟨V,hp,hv,ht⟩ := h
  rw [Layout.res_iff] at hr
  obtain ⟨f,⟨s,c,k,hk,hf⟩,he⟩ := hr
  choose r hg hd using Gauss.dense
  let K := fun (n : ℕ) (z : X × Y) => r c n * ∏ i ∈ s, r (k i z) n
  have hk' (n : ℕ) : (L.prod M).Pure (K n) :=
    ⟨s,r c n, fun i z => r (k i z) n, fun i => (hk i).then_apply (fun t => r t n),fun _ => rfl⟩
  have hkg (n : ℕ) (z : X × Y) : Gauss (K n z) := by
    apply (hg _ _).mul
    clear hk' K hf
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact Gauss.one
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (hg _ _).mul ih
  have hkt (z : X × Y) : Tendsto (fun n => K n z) atTop (𝓝 (f z)) := by
    rw [hf]
    exact (hd _).mul (tendsto_finset_prod _ fun i _ => hd _)
  refine ⟨fun n y => ∑ x, V n x * K n (x,y),fun n => (hp n).res ?_,
    fun n y => Gauss.sum fun x => (hv n x).mul (hkg _ _), fun y => ?_⟩
  · rw [Layout.res_iff]
    exact ⟨_,hk' n,fun _ => rfl⟩
  · rw [he]
    exact tendsto_finset_sum _ (fun i _ => (ht i).mul (hkt _))


def mux (m x y : E I) : E I := fun i => if m i = 0 then x i else y i
lemma mux_zero (x y : E I) : mux 0 x y = x := by ext; simp [mux]
lemma mux_invol (m x y : E I) : mux m (mux m x y) (mux m y x) = x := by
  ext i; by_cases h : m i = 0 <;> simp [mux,h]
lemma mux_add (m x y q : E I) : mux m (x+q) (y+q) = mux m x y + q := by
  ext i; by_cases h : m i = 0 <;> simp [mux,h]

def wt (m : E I) := ∑ i, if m i = 0 then (0 : ℕ) else 1

def channel (m : E I) (z : (E I × E I) × (E I × E I)) : ℂ :=
  (if z.1.1 = mux m z.2.1 z.2.2 then 1 else 0) *
    (if z.1.2 = mux m z.2.2 z.2.1 then 1 else 0)

lemma bits_F : bits F = 1 := by simp [bits_eq,F,ZMod.card]

lemma channel_grid (m : E I) : GridPrice (frame.layout (E I) (E I)) (channel m)
    (4*(Fintype.card I : ℝ) - 4/5*wt m) := by
  let d := fun i => if m i = 0 then frame.d else frame.e
  let e := fun i => if m i = 0 then frame.e else frame.d
  have h := TP.tpi fun i => (tp_wire frame.a (d i) F).tmul (tp_wire frame.b (e i) F)
  let j := fun z : (E I × E I) × (E I × E I) => fun i =>
    ((z.1.1 i, mux m z.2.1 z.2.2 i),(z.1.2 i, mux m z.2.2 z.2.1 i))
  have hj : (frame.layout (E I) (E I)).Local
      (Layout.pi (fun i => (Layout.wire frame.a (d i) F).prod (Layout.wire frame.b (e i) F))) j := by
    intro s x y h i
    refine ⟨⟨fun ha => congrFun (h.1.1 ha) i,?_⟩,fun hb => congrFun (h.1.2 hb) i,?_⟩
    · intro hd
      by_cases hi : m i = 0
      · simp only [d,hi,if_true] at hd
        simp [j,mux,hi,h.2.1 hd]
      · simp only [d,hi,if_false] at hd
        simp [j,mux,hi,h.2.2 hd]
    · intro he
      by_cases hi : m i = 0
      · simp only [e,hi,if_true] at he
        simp [j,mux,hi,h.2.2 he]
      · simp only [e,hi,if_false] at he
        simp [j,mux,hi,h.2.1 he]
  refine GridPrice.of_tp (((h.pull hj).mono ?_).congr ?_) ?_
  · obtain ⟨_,_,_,_,_,_,ad,be,bd,ae⟩ := frame_metric
    refine le_of_eq ?_
    unfold wt
    push_cast
    rw [Finset.mul_sum, show (4:ℝ) * Fintype.card I = ∑ _i : I, (4:ℝ) by simp [mul_comm],
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : m i = 0 <;> norm_num [bits_F,d,e,hi,ad,be,bd,ae]
  · intro z
    have hw (x y : F) : wire F ℂ (x,y) = if x = y then 1 else 0 := by
      by_cases h : x=y <;> simp [wire,h]
    simp only [j,channel,tpi,tmul,hw,Finset.prod_mul_distrib]
    have he (x y : E I) : (∏ i, if x i = y i then (1:ℂ) else 0) = if x = y then 1 else 0 := by
      simpa using MagicAverage.prod_eq_ite x y (fun _ => 1)
    exact congrArg₂ (· * ·) (he z.1.1 (mux m z.2.1 z.2.2)) (he z.1.2 (mux m z.2.2 z.2.1))
  · intro z
    exact (Gauss.ite _ Gauss.one Gauss.zero).mul (Gauss.ite _ Gauss.one Gauss.zero)


abbrev Side (H I : Type) := (E H × E I) × E I
abbrev Square (H I : Type) := Side H I × Side H I

def path (m : E I) (w : E H) (d : Labels I) (z : Square H I) : ℂ :=
  (if z.1.1.1+w = z.2.1.1 then 1 else 0) *
  channel m ((z.1.1.2+d.2,z.1.2+d.2),(z.2.1.2,z.2.2)) *
  signF (dotF d.1 z.1.1.2) * signF (dotF d.1 z.1.2)

lemma grid_wire (a b : Plane) (X : Type) [Finite X] :
    GridPrice (Layout.wire a b X) (wire X ℂ) (dist a b * bits X) :=
  GridPrice.of_tp (tp_wire a b X) fun _ => Gauss.ite _ Gauss.one Gauss.zero

set_option maxHeartbeats 800000 in
lemma grid_route {D : Type} [Fintype D] (m : E I) (w : E H)
    (d : D → Labels I) (c : D → E H → ℂ) :
    GridPrice (frame.layout (E H × E I) (E I))
      (fun z => ∑ i, c i z.1.1.1 * path m w (d i) z)
      (4*(Fintype.card I : ℝ) + 2 * Fintype.card H - 4/5*wt m + 6/5*bits D) := by
  let W := (D × D) × (E H × E H) × ((E I × E I) × (E I × E I))
  let A := (Layout.wire frame.a frame.b D).prod
    ((Layout.wire frame.a frame.d (E H)).prod (frame.layout (E I) (E I)))
  let L := A.prod (frame.layout (E H × E I) (E I))
  let ea : W × Square H I → ℂ := fun z =>
    (if z.1.2.1.1 = z.2.1.1.1+w then 1 else 0) *
    (if z.1.2.2.1.1 = z.2.1.1.2+(d z.1.1.1).2 then 1 else 0) *
    c z.1.1.1 z.2.1.1.1 * signF (dotF (d z.1.1.1).1 z.2.1.1.2)
  let eb : W × Square H I → ℂ := fun z =>
    (if z.1.2.2.1.2 = z.2.1.2+(d z.1.1.2).2 then 1 else 0) *
    signF (dotF (d z.1.1.2).1 z.2.1.2)
  let ed : W × Square H I → ℂ := fun z =>
    (if z.1.2.1.2 = z.2.2.1.1 then 1 else 0) *
    (if z.1.2.2.2.1 = z.2.2.1.2 then 1 else 0)
  let ee : W × Square H I → ℂ := fun z => if z.1.2.2.2.2 = z.2.2.2 then 1 else 0
  have ha : L.At frame.a ea := by
    intro x y h; unfold ea
    rw [h.1.1.1 rfl,h.1.2.1.1 rfl,h.1.2.2.1.1 rfl,h.2.1.1 rfl]
  have hb : L.At frame.b eb := by
    intro x y h; unfold eb
    rw [h.1.1.2 rfl,h.1.2.2.1.2 rfl,h.2.1.2 rfl]
  have hd : L.At frame.d ed := by
    intro x y h; unfold ed
    rw [h.1.2.1.2 rfl,h.1.2.2.2.1 rfl,h.2.2.1 rfl]
  have he : L.At frame.e ee := by
    intro x y h; unfold ee
    rw [h.1.2.2.2.2 rfl,h.2.2.2 rfl]
  have hp := (grid_wire frame.a frame.b D).tmul
    ((grid_wire frame.a frame.d (E H)).tmul (channel_grid m))
  apply (hp.mono ?_).resAny
  · rw [Layout.res_iff]
    refine ⟨_, ((ha.pure.mul hb.pure).mul hd.pure).mul he.pure, ?_⟩
    rintro ⟨⟨⟨a,x⟩,y⟩,⟨b,u⟩,v⟩
    simp [W,ea,eb,ed,ee,tmul,wire,Fintype.sum_prod_type, mul_ite,ite_mul,path]
    by_cases h : a+w=b <;> simp only [h,if_true,if_false]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · obtain ⟨_,_,_,_,hab,_,had,_⟩ := frame_metric
    rw [hab,had,bits_E]
    linarith


def packet (f g : Input H I → ℂ) : Square H I → ℂ :=
  joinFaces (entries (slices f)) (entries (slices g))

def Admitted (f : Input H I → ℂ) (r : ℕ) : Prop :=
  ∀ {a b : Plane}, Triangle a b 0 (3/5) →
    GridPrice (face a b 0 (E H × E I) (E I) (Labels I)) (entries (slices f))
      (2 * (Fintype.card I : ℝ) + 3/5 * Fintype.card H + (1+3/5) * Real.logb 2 r)

lemma admit_gather (v : QState n) (L : (Input H I × E J) →ₗ[F] Word n) (c : ℂ)
    (r : ℕ) (hr : stabRank v ≤ r) :
    Admitted (fun z => c * gather L v z) r := by
  intro a b ht
  refine (((grid_gather v L ht).smul c).mono ?_).congr ?_
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    by_cases h : stabRank v = 0
    · rw [h,Nat.cast_zero,Real.logb_zero]
      by_cases h' : r = 0
      · simp [h']
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero h'))
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero h)
      (by exact_mod_cast hr)
  · intro z
    simp [entries,slices,mul_assoc]

def Cheap (m : E I) (w : E H) (U : Square H I → ℂ) (t : ℝ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (d : D → Labels I) (c : D → E H → ℂ),
    (∀ z, U z = ∑ i, c i z.1.1.1 * path m w (d i) z) ∧ bits D ≤ t

lemma frame_bound {r : ℕ} {f g : Input H I → ℂ}
    (hf : Admitted f r) (hg : Admitted g r)
    (G : E H → E I) (Gwt : ∀ w, w ≠ 0 → (40 : ℝ) * Fintype.card H ≤ wt (G w))
    (U : E H → Square H I → ℂ) (uz : U 0 = 0)
    (uc : ∀ w, w ≠ 0 → Cheap (G w) w (U w) (24 * Fintype.card H))
    (hlarge : 26000 ≤ Fintype.card H)
    (he : 4 * ∑ z, ‖packet f g z - (∑ w, U w z) - Corners.identity _ _ z‖^2 <
        (Fintype.card (Side H I) : ℝ)) :
    (Fintype.card H : ℝ) / 4 - 3200 < Real.logb 2 r := by
  obtain ⟨ha,hb,hd,he',ab,de,ad,be,_,_⟩ := frame_metric
  have hf' := hf (a:=frame.a) (b:=frame.b) ⟨ha,hb,by rw [ab]; norm_num,by norm_num,by norm_num⟩
  have hg' := hg (a:=frame.d) (b:=frame.e) ⟨hd,he',by rw [de]; norm_num,by norm_num,by norm_num⟩
  have hp := grid_join frame 0 hf' hg'
  let P := 4*(Fintype.card I : ℝ) + 2 * Fintype.card H - 16/5 * Fintype.card H
  have hw (w : E H) : GridPrice (frame.layout (E H × E I) (E I)) (U w) P := by
    by_cases h : w = 0
    · rw [h,uz]
      exact GridPrice.zero ..
    obtain ⟨D,ft,d,c,hc,ht⟩ := uc w h
    refine ((grid_route (G w) w d c).mono ?_).congr (fun z => (hc z).symm)
    unfold P
    linarith [Gwt w h]
  have width := frame.width_layout (E H × E I) (E I)
  have h := frame.lower (hp.minus (GridPrice.sum width hw) width)
    double_zero double_zero (by rw [frame_width]; norm_num) he
  rw [frame_width,bits_prod,bits_E,bits_E,ad,be] at h
  have hc : (26000:ℝ) ≤ Fintype.card H := by exact_mod_cast hlarge
  unfold P at h
  rw [← sub_lt_iff_lt_add, lt_max_iff] at h
  rcases h with h | h <;> linarith

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped Classical BigOperators ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor
open StabilizerRank
namespace ApproxStabilizerRank.PlaneProof
variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {n : ℕ}

lemma sumF {R : Type} [AddCommMonoid R] (f : F → R) : ∑ i, f i = f 0 + f 1 := by
  rw [← Equiv.sum_comp asBool.symm,Fintype.sum_bool,add_comm]
  rfl

lemma card_E (I : Type) [Fintype I] : Fintype.card (E I) = 2 ^ Fintype.card I := by
  simp [E,F,ZMod.card,Fintype.card_fun]

lemma expect_pi (f : I → J → ℝ) :
    (𝔼 x : I → J, ∏ i, f i (x i)) = ∏ i, 𝔼 j, f i j := by
  simp only [Finset.expect_eq_sum_div_card,Finset.card_univ,Finset.prod_div_distrib,
    Fintype.prod_sum,Fintype.card_fun,Finset.prod_const,Nat.cast_pow]

lemma expect_pick [Nonempty I] {f : I → ℝ} {a : ℝ} (h : (𝔼 x, f x) ≤ a) :
    ∃ i, f i ≤ a := by
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h
  exact ⟨i,hi⟩

def hits (u v : F) : ℕ := if u = 0 ∧ v = 0 then 0 else 1
def size (d : Labels I) := ∑ i, hits (d.1 i) (d.2 i)

lemma label_sum (a : ℝ) : (∑ d : Labels I, a ^ size d) = (1+3*a)^Fintype.card I := by
  let e : (I → F × F) ≃ Labels I := Equiv.arrowProdEquivProdArrow I (fun _ => F) (fun _ => F)
  rw [← Equiv.sum_comp e]
  let f := fun (_ : I) (d : F × F) => a ^ hits d.1 d.2
  have hf (i : I) : ∑ d, f i d = 1+3*a := by
    rw [Fintype.sum_prod_type]
    simp only [sumF,f,hits]
    norm_num
    ring
  calc
    _ = ∑ x : I → F × F, ∏ i, f i (x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold f
      rw [Finset.prod_pow_eq_pow_sum]
      rfl
    _ = _ := by rw [← Fintype.prod_sum f]; simp [hf]

abbrev Sparse (I : Type) [Fintype I] (t : ℕ) := { d : Labels I // size d ≤ t }

lemma sparse_bound {h : ℕ} (hi : Fintype.card I = 92*h) :
    bits (Sparse I (3*h)) ≤ 24 * h := by
  let a : ℝ := 1/89
  let B := Sparse I (3*h)
  have ha : 0 < a := by norm_num [a]
  have h1 : a ≤ 1 := by norm_num [a]
  have hB : (Fintype.card B : ℝ) ≤ 2 ^ (24*h) := by
    apply le_of_mul_le_mul_right _ (pow_pos ha (3*h))
    calc
      _ = ∑ _ : B, a ^ (3*h) := by simp
      _ ≤ ∑ i : B, a ^ size i.val := Finset.sum_le_sum fun i _ =>
            pow_le_pow_of_le_one ha.le h1 i.property
      _ ≤ ∑ d : Labels I, a ^ size d := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun d : Labels I => size d ≤ 3*h)]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
      _ ≤ _ := by
        rw [label_sum,hi,pow_mul,pow_mul,pow_mul,← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by norm_num [a]) _
  have hn : Nonempty B := ⟨⟨0,by simp [size,hits]⟩⟩
  rw [bits_eq]
  have hh := Real.logb_le_logb_of_le (show (1:ℝ)<2 by norm_num)
    (show (0:ℝ) < Fintype.card B by positivity) hB
  simpa [Real.logb_pow] using hh



def encode (r : I → E H) : E H →ₗ[F] E I :=
  LinearMap.pi fun i => dotF (r i)

lemma row_mean {u : E H} (hu : u ≠ 0) :
    (𝔼 r : E H, (3/4 : ℝ) ^ (if dotF r u = 0 then (0 : ℕ) else 1)) = 7/8 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have hi' := (two_cases (u i)).resolve_left hi
  let f := fun r => (3/4 : ℝ) ^ (if dotF r u = 0 then (0 : ℕ) else 1)
  have h (r : E H) : f r + f (r + singleF i) = 7/4 := by
    rcases two_cases (dotF r u) with a | a <;>
      norm_num [f,dot_add,dot_single,hi',a,show (1:F)+1 = 0 from double_zero 1]
  have hh : (𝔼 r, f r) = 𝔼 r, f (r + singleF i) := by
    simp only [Finset.expect_eq_sum_div_card]
    rw [← Equiv.sum_comp (Equiv.addRight (singleF i)) f]
    rfl
  have hs : (𝔼 r, f r) + (𝔼 r, f (r+singleF i)) = 7/4 := by
    rw [← Finset.expect_add_distrib]
    simp [h]
  rw [← hh] at hs
  change (𝔼 r, f r) = _
  linarith

lemma code_exists (H I : Type) [Fintype H] [Fintype I]
    (hi : Fintype.card I = 92 * Fintype.card H) :
    ∃ G : E H →ₗ[F] E I, ∀ w, w ≠ 0 → (40 : ℝ) * Fintype.card H ≤ wt (G w) := by
  let f := fun (r : I → E H) (u : E H) =>
    if u = 0 then 0 else (3/4 : ℝ) ^ wt (encode r u)
  have h (u : E H) : (𝔼 r, f r u) ≤ (7/8 : ℝ) ^ Fintype.card I := by
    by_cases hu : u = 0
    · simp only [f,hu,if_true,Finset.expect_const_zero]; positivity
    let g := fun (_ : I) (v : E H) =>
      (3/4 : ℝ) ^ (if dotF v u = 0 then (0 : ℕ) else 1)
    have he : (𝔼 r, f r u) = ∏ i, 𝔼 v, g i v := by
      rw [← expect_pi g]
      refine Finset.expect_congr rfl fun r _ => ?_
      rw [show f r u = _ from if_neg hu]
      unfold g
      rw [Finset.prod_pow_eq_pow_sum]
      rfl
    rw [he]
    simp only [g,row_mean hu,Finset.prod_const,Finset.card_univ,le_refl]
  have hsum : (𝔼 r, ∑ u, f r u) ≤ (3/4 : ℝ) ^ (40 * Fintype.card H) := by
    rw [Finset.expect_sum_comm]
    refine le_trans (Finset.sum_le_sum (fun u _ => h u)) ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_E,hi,Nat.cast_pow,
      Nat.cast_ofNat,pow_mul,pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  obtain ⟨r,hr⟩ := expect_pick hsum
  refine ⟨encode r, fun w hw => ?_⟩
  have hk := (Finset.single_le_sum (f:=f r) (s:=Finset.univ)
    (fun u _ => by unfold f; split <;> positivity) (Finset.mem_univ w)).trans hr
  simp only [f,hw,if_false] at hk
  have hl : 40 * Fintype.card H ≤ wt (encode r w) := by
    by_contra! hlt
    exact hk.not_gt (pow_right_strictAnti₀ (by norm_num) (by norm_num) hlt)
  exact_mod_cast hl

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped Classical BigOperators ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor
open StabilizerRank
namespace ApproxStabilizerRank.PlaneProof
variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {n : ℕ}
open MagicAverage Matrix
variable [DecidableEq I] [DecidableEq J]

def had (f : E I → ℂ) (x : E I) : ℂ := ∑ a, signF (dotF a x) * f a

lemma had_had (f : E I → ℂ) (x : E I) :
    had (had f) x = Fintype.card (E I) * f x := by
  simp only [had, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh (a : E I) :
      (∑ b, signF (dotF b x) * (signF (dotF a b) * f a)) =
        if a = x then (Fintype.card (E I) : ℂ) * f x else 0 := by
    by_cases he : a = x
    · simp [he, dot_comm x, ← mul_assoc]
    simp only [if_neg he, dot_comm _ x,← mul_assoc, ← sign_add, ← Finset.sum_mul,
      ← LinearMap.add_apply,← dot_add]
    rw [sign_orthogonal,zero_mul]
    intro h
    have hh := dot_injective (h.trans dot_zero.symm)
    exact he (by rw [← add_left_cancel_iff (a := x),double_zero]; exact hh)
  simp only [hh,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma had_pair (f g : E I → ℂ) :
    (∑ x, star (had f x) * g x) = ∑ x, star (f x) * had g x := by
  simp only [had,star_sum,star_mul,sign_star,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [dot_comm]

lemma had_mass (f : E I → ℂ) :
    (∑ x, ‖had f x‖^2) = (Fintype.card (E I) : ℝ) * ∑ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast,
    ← star_prod]
  rw [had_pair]
  simp only [had_had,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma had_mean (f : E I → ℂ) :
    (𝔼 x, ‖∑ a, signF (dotF a x) * f a‖^2) = ∑ a, ‖f a‖^2 := by
  change (𝔼 x, ‖had f x‖^2) = _
  rw [Finset.expect_eq_sum_div_card,had_mass,Finset.card_univ,mul_div_cancel_left₀]
  positivity

lemma had_mean₂ (f : E I → E J → ℂ) :
    (𝔼 x, 𝔼 y, ‖∑ a, ∑ b, signF (dotF a x) * signF (dotF b y) * f a b‖^2) =
      ∑ a, ∑ b, ‖f a b‖^2 := by
  simp only [mul_assoc,← Finset.mul_sum]
  rw [Finset.expect_comm]
  simp_rw [had_mean]
  rw [Finset.expect_sum_comm]
  simp_rw [had_mean]

lemma magic_norm (x : Word n) : ‖T n (asBits n x)‖ ^ 2 = (Fintype.card (Word n) : ℝ)⁻¹ := by
  have h (b : Bool) : ‖bitT b‖ ^ 2 = (2:ℝ)⁻¹ := by
    cases b <;> simp [bitT,norm_div,norm_ω,div_pow,Real.sq_sqrt,inv_pow]
  simp [T,norm_prod,← Finset.prod_pow,h,word_card,inv_pow]

def ampT (v : QState n) : Word n → ℂ :=
  had fun x => star (T n (asBits n x)) * v (asBits n x)

lemma ampT_0 (v : QState n) :
    ampT v 0 = ∑ x, star (T n x) * v x := by
  rw [← Equiv.sum_comp (asBits n) (fun x => star (T n x)*v x)]
  simp [ampT,had]

lemma ampT_mass (v : QState n) :
    (∑ e, ‖ampT v e‖^2) = ∑ x, ‖v x‖^2 := by
  unfold ampT
  rw [had_mass, ← Equiv.sum_comp (asBits n) (fun x => ‖v x‖^2)]
  simp only [norm_mul,norm_star,mul_pow,magic_norm,← Finset.mul_sum,
    mul_inv_cancel_left₀ (show (Fintype.card (Word n) : ℝ) ≠ 0 by positivity)]

lemma ampT_sum (v : QState n) (x : Word n) :
    v (asBits n x) = (∑ e, signF (dotF e x) * ampT v e) * T n (asBits n x) := by
  change _ = had (ampT v) x * _
  rw [ampT,had_had]
  have h : star (T n (asBits n x)) * T n (asBits n x) = (Fintype.card (Word n) : ℂ)⁻¹ := by
    rw [star_prod, ← Complex.ofReal_pow,magic_norm,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [mul_assoc, mul_right_comm (star _), h, mul_inv_cancel_left₀ (show (Fintype.card (Word n) : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]


lemma ampT_T (e : Word n) : ampT (T n) e = if e = 0 then 1 else 0 := by
  unfold ampT had
  simp only [star_prod,← Complex.ofReal_pow,magic_norm,Complex.ofReal_inv,Complex.ofReal_natCast,
    ← Finset.sum_mul,dot_comm _ e]
  by_cases h : e = 0
  · simp [h,mul_inv_cancel₀ (show (Fintype.card (Word n) : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]
  rw [sign_orthogonal,zero_mul,if_neg h]
  exact fun he => h (dot_injective (he.trans dot_zero.symm))

lemma ampT_bound (v : QState n) (hv : ampT v 0 = 1)
    (he : (∑ x, ‖v x - T n x‖^2) ≤ 1/16) : ∑ e, ‖ampT v e‖^2 ≤ 17/16 := by
  change (∑ x, ‖(v - T n) x‖^2) ≤ _ at he
  rw [← ampT_mass] at he
  have h (e : Word n) :
      ‖ampT v e‖^2 = ‖ampT (v-T n) e‖^2 + if e = 0 then (1:ℝ) else 0 := by
    have hsub : ampT (v-T n) e = ampT v e - ampT (T n) e := by
      simp only [ampT,had, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hsub,ampT_T]
    split_ifs with hh <;> simp [hh,hv]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp
  linarith

def twisted (v : QState n) (b : Word n) : QState n := rot (asBits n b) *ᵥ v

lemma rank_twist (v : QState n) (b : Word n) :
    stabRank (twisted v b) ≤ stabRank v :=
  ((dec_rank v).rotate _).rank_le

lemma twist_sum (v : QState n) (b x : Word n) :
    twisted v b (asBits n x) =
      ∑ e, signF (dotF e b) * ampT v e * (signF (dotF e x) * T n (asBits n x)) := by
  have h : shift (asBits n b) (asBits n x) = asBits n (b+x) := (asBits_add b x).symm
  rw [twisted, rot_vec,h,ampT_sum v (b+x)]
  rw [mul_left_comm,← h,weight_T,Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ => by rw [map_add,sign_add]; ring

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped Classical BigOperators ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor
open StabilizerRank
namespace ApproxStabilizerRank.PlaneProof
variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {n : ℕ}

lemma mux_iff (m x y u v q : E I) :
    x+q = mux m u v ∧ y+q = mux m v u ↔
      u = mux m x y + q ∧ v = mux m y x + q := by
  constructor
  · rintro ⟨ha,hb⟩
    rw [← mux_add,← mux_add m y x,ha,hb,mux_invol,mux_invol]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rw [mux_add,mux_add,mux_invol,mux_invol]
    exact ⟨rfl,rfl⟩

lemma path_eval (m : E I) (w : E H) (d : Labels I) (a b : E H) (x y u v : E I) :
    path m w d (((a,x),y),(b,u),v) =
      if ((a+w,mux m x y+d.2),mux m y x+d.2) = ((b,u),v)
      then signF (dotF d.1 (x+y)) else 0 := by
  have h := mux_iff m x y u v d.2
  simp only [path,channel,Prod.mk.injEq,map_add,sign_add]
  split_ifs <;> first | simp_all only [one_mul,mul_one,zero_mul,mul_zero] <;> grind

lemma path_mass (m : E I) (w : E H) (d : Labels I) (z : Side H I) :
    (∑ t, ‖path m w d (z,t)‖^2) = 1 := by
  rcases z with ⟨⟨a,x⟩,y⟩
  have he (t : Side H I) :
      ‖path m w d (((a,x),y),t)‖^2 =
      if ((a+w,mux m x y+d.2),mux m y x+d.2) = t then 1 else 0 := by
    rcases t with ⟨⟨b,u⟩,v⟩
    rw [path_eval]
    split_ifs <;> simp
  simp [he]

lemma path_id (z : Square H I) : path 0 0 0 z = Corners.identity _ _ z := by
  rcases z with ⟨⟨⟨a,x⟩,y⟩,⟨b,u⟩,v⟩
  simp [path_eval,mux_zero,Corners.identity]

def mix (m x : E I) : E I := fun i => m i * x i

lemma mix_add (m n x : E I) : mix (m+n) x = mix m x + mix n x :=
  funext fun i => add_mul _ _ _

lemma mux_eq (m x y : E I) : mux m x y = x + mix m (x+y) := by
  ext i
  rcases two_cases (m i) with h|h <;> simp [mux,mix,h,← add_assoc,double_zero]

lemma pair_test (m x y u v q : E I) :
    u+(x+y) = v ∧ (mix m (x+y)+q)+x = u ↔
      u = mux m x y + q ∧ v = mux m y x + q := by
  rw [mux_eq,mux_eq m y x,add_comm y x]
  constructor
  · rintro ⟨rfl,rfl⟩
    constructor
    · ac_rfl
    · rw [show ∀ z : E I, z+x+(x+y) = y+z from fun z => by
        rw [← add_assoc,add_assoc z x x,double_zero,add_zero,add_comm]]
      ac_rfl
  · rintro ⟨rfl,rfl⟩
    constructor
    · rw [show ∀ z : E I, x+z+q+(x+y)=y+z+q from fun z => by
        rw [show x+z+q+(x+y)=(x+x)+(y+z+q) by ac_rfl,double_zero,zero_add]]
    · ac_rfl

lemma sign_pair (x y : E I) :
    (∑ v, signF (dotF x v) * signF (dotF y v)) =
    if x = y then (Fintype.card (E I) : ℂ) else 0 := by
  by_cases h : x=y
  · simp [h]
  simp only [← sign_add,← LinearMap.add_apply, ← dot_add]
  rw [if_neg h]
  apply sign_orthogonal
  intro he
  have hh := dot_injective (he.trans dot_zero.symm)
  exact h (add_right_cancel (hh.trans (double_zero y).symm))



def plusKey (m : E I) (d : Labels I) : Labels I := (m+d.1,m+d.2)

def twistKey (m : E I) (d : Labels I) (z : Labels I) : ℂ :=
  signF (dotF (plusKey m d).1 z.1) *
    signF (dotF (mix m z.1 + (plusKey m d).2) z.2)

lemma twistKey_pair (m k : E I) (d e z : Labels I) :
    twistKey m d z * star (twistKey k e z) = twistKey (m+k) (d+e) z := by
  have hp : plusKey (m+k) (d+e) = plusKey m d + plusKey k e := by
    ext <;> simp only [plusKey,Prod.fst_add,Prod.snd_add,Pi.add_apply] <;> ac_rfl
  simp only [twistKey,hp,Prod.fst_add,Prod.snd_add,mix_add,star_mul,sign_star,dot_add,
    LinearMap.add_apply,sign_add]
  ring

lemma bell_reduce (f : Labels I → ℂ) (x y u v : E I) :
    (∑ z, f z * (bell z x y * star (bell z u v))) =
    if u+(x+y) = v then
      ∑ b, f (x+y,b) * (signF (dotF x b) * signF (dotF u b)) else 0 := by
  have he (a : E I) : x+a = y ↔ a = x+y := by
    rw [← add_left_cancel_iff (a := x) (b := a) (c := x+y),← add_assoc,double_zero,zero_add]
  rw [Fintype.sum_prod_type]
  have hs := Finset.sum_eq_single (s:=Finset.univ) (x+y)
    (f:=fun a => ∑ b, f (a,b) * (bell (a,b) x y * star (bell (a,b) u v)))
  rw [hs]
  · by_cases h : u+(x+y) = v <;> simp [bell,h,he,dot_comm x,dot_comm u]
  · intro a _ h
    simp [bell,he,h]
  · simp

lemma swap_transform (m : E I) (d : Labels I) (x y u v : E I) :
    (∑ z, twistKey m d z * (bell z x y * star (bell z u v))) =
    (Fintype.card (E I) : ℂ) *
      if u = mux m x y + (plusKey m d).2 ∧ v = mux m y x + (plusKey m d).2
      then signF (dotF (plusKey m d).1 (x+y)) else 0 := by
  simp only [bell_reduce,← pair_test]
  by_cases h : u+(x+y) = v
  · simp only [h,eq_self,if_true,true_and,twistKey]
    simp only [mul_assoc,← Finset.mul_sum]
    have hc (a : E I) : (∑ b, signF (dotF a b) * (signF (dotF x b) * signF (dotF u b))) =
        if a+x = u then (Fintype.card (E I) : ℂ) else 0 := by
      rw [← sign_pair (a+x) u]
      simp only [dot_add,LinearMap.add_apply,sign_add,mul_assoc]
    rw [hc]
    split_ifs <;> ring
  · simp [h]


structure Outcome (H I : Type) where
  tag : Labels I
  coeff : E H → ℂ
  rate : ℝ
  ncoeff : ∀ a, ‖coeff a‖^2 = rate
  unit : rate ≤ 1

namespace Outcome
variable (e g : Outcome H I) (G : E H →ₗ[F] E I) (φ : Labels I → ℂ)
lemma nonneg : 0 ≤ e.rate := by rw [← e.ncoeff 0]; positivity

def signal (z : Input H I) : ℂ :=
  e.coeff z.1 * φ z.2 * twistKey (G z.1) e.tag z.2

def walk (w : E H) (z : Square H I) : ℂ :=
  e.coeff z.1.1.1 * star (g.coeff z.2.1.1) *
    path (G w) w (plusKey (G w) (e.tag + g.tag)) z

lemma walk_support (z : Square H I) (w : E H) (hw : w ≠ z.1.1.1+z.2.1.1) :
    e.walk g G w z = 0 := by
  have h : z.1.1.1+w ≠ z.2.1.1 := by
    intro he
    apply hw
    rw [← he,← add_assoc,double_zero,zero_add]
  simp [walk,path,h]

lemma walk_mass (w : E H) :
    (∑ z, ‖e.walk g G w z‖^2) =
      e.rate * g.rate * Fintype.card (Side H I) := by
  rw [Fintype.sum_prod_type]
  have he (x : Side H I) :
      ∑ y, ‖e.walk g G w (x,y)‖^2 = e.rate * g.rate := by
    simp only [walk,norm_mul,mul_pow,norm_star,e.ncoeff,g.ncoeff,← Finset.mul_sum,
      path_mass,mul_one]
  simp [he,mul_comm]

lemma packet_signal (hφ : ∀ z, ‖φ z‖ = 1) (z : Square H I) :
    packet (e.signal G φ) (g.signal G φ) z =
      Fintype.card (E I) * (∑ w, e.walk g G w z) := by
  rw [Finset.sum_eq_single (z.1.1.1+z.2.1.1) (fun b _ hb => e.walk_support g G z b hb)
    (by simp)]
  rcases z with ⟨⟨⟨a,x⟩,y⟩,⟨b,u⟩,v⟩
  have hs (z : Labels I) :
      (e.signal G φ (a,z) * bell z x y) * star (g.signal G φ (b,z) * bell z u v) =
      e.coeff a * star (g.coeff b) *
        (twistKey (G (a+b)) (e.tag+g.tag) z * (bell z x y * star (bell z u v))) := by
    have hh : star (φ z) * φ z = 1 := by rw [star_prod,hφ]; norm_num
    rw [map_add,← twistKey_pair]
    simp only [signal,star_mul]
    linear_combination e.coeff a * star (g.coeff b) * twistKey (G a) e.tag z *
      star (twistKey (G b) g.tag z) * bell z x y * star (bell z u v) * hh
  simp only [packet,joinFaces,entries,slices,Matrix.of_apply,hs,← Finset.mul_sum,walk,path_eval,
    Prod.mk.injEq,← add_assoc a a,double_zero,zero_add,eq_self,true_and]
  rw [swap_transform]
  simp only [eq_comm (a:=u),eq_comm (a:=v)]
  ring

end Outcome

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped Classical BigOperators ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor
open StabilizerRank
namespace ApproxStabilizerRank.PlaneProof
variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {n : ℕ}

abbrev ErrorPair (n : ℕ) := Word n × Word n

def char (e b : ErrorPair n) := signF (dotF e.1 b.1) * signF (dotF e.2 b.2)

lemma mean_char (f : ErrorPair n → ℂ) :
    (𝔼 b : Word n, 𝔼 c : Word n, ‖∑ e, char e (b,c) * f e‖^2) =
    ∑ e, ‖f e‖^2 := by
  simp only [Fintype.sum_prod_type,char]
  exact had_mean₂ (fun a b => f (a,b))

def mixSignal (G : E H →ₗ[F] E I) (φ : Labels I → ℂ)
    (u : Word n → Outcome H I) (α : Word n → ℂ) (b : Word n) (z : Input H I) : ℂ :=
  ∑ e, signF (dotF e b) * α e * (u e).signal G φ z

def weightPair (α : Word n → ℂ) (e : ErrorPair n) : ℂ := α e.1 * star (α e.2)
def blockTerm (G : E H →ₗ[F] E I) (u : Word n → Outcome H I)
    (α : Word n → ℂ) (e : ErrorPair n) (w : E H) (z : Square H I) : ℂ :=
  weightPair α e * (u e.1).walk (u e.2) G w z

lemma packet_mix (G : E H →ₗ[F] E I) (φ : Labels I → ℂ)
    (hφ : ∀ z, ‖φ z‖ = 1) (u : Word n → Outcome H I)
    (α : Word n → ℂ) (b : ErrorPair n) (z : Square H I) :
    packet ((Fintype.card (E I) : ℂ)⁻¹ • mixSignal G φ u α b.1)
        (mixSignal G φ u α b.2) z =
      ∑ e, char e b * ∑ w, blockTerm G u α e w z := by
  have hd : (Fintype.card (E I) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let f := fun (e : ErrorPair n) (v : Labels I) =>
    entries (slices ((u e.1).signal G φ)) (z.1,v) *
    star (entries (slices ((u e.2).signal G φ)) (z.2,v))
  have hf (e : ErrorPair n) : ∑ w, blockTerm G u α e w z =
      weightPair α e * ((Fintype.card (E I) : ℂ)⁻¹ * ∑ v, f e v) := by
    simp only [blockTerm,← Finset.mul_sum]
    change _ = _ * (_ * packet _ _ z)
    rw [Outcome.packet_signal _ _ _ _ hφ,inv_mul_cancel_left₀ hd]
  simp_rw [hf]
  rw [Fintype.sum_prod_type]
  simp only [packet,joinFaces,entries,slices,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,mixSignal,
    star_mul,star_sum,sign_star,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [f,entries,slices,Matrix.of_apply,char,weightPair,star_mul]
  ring


section Remove
variable (G : E H →ₗ[F] E I) (u : Word n → Outcome H I) (α : Word n → ℂ)
    (b : ErrorPair n) (s : ℕ)

def joint (e : ErrorPair n) := (u e.1).tag + (u e.2).tag

def correction (w : E H) (z : Square H I) :=
  if w = 0 then 0 else
    ∑ e, if size (joint u e) ≤ s then char e b * blockTerm G u α e w z else 0

lemma correction_cheap (w : E H) (hw : w ≠ 0) :
    Cheap (G w) w (correction G u α b s w) (bits (Sparse I s)) := by
  let C := fun (e : ErrorPair n) (a : E H) =>
    char e b * weightPair α e * ((u e.1).coeff a * star ((u e.2).coeff (a+w)))
  let d := fun i : Sparse I s => plusKey (G w) i.val
  let c := fun (i : Sparse I s) (a : E H) =>
    ∑ e, if joint u e = i.val then C e a else 0
  refine ⟨Sparse I s,inferInstance,d,c,?_,le_rfl⟩
  intro z
  simp only [correction,hw,if_false,c,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : size (joint u e) ≤ s
  · let i : Sparse I s := ⟨joint u e,he⟩
    rw [if_pos he,Finset.sum_eq_single i]
    · simp only [i,d,if_true,C,blockTerm,Outcome.walk,joint]
      by_cases hz : z.1.1.1 + w = z.2.1.1
      · rw [hz]; ring
      · simp [path,hz]
    · intro j _ hj
      have hn : joint u e ≠ j.val := fun h => hj (Subtype.ext h.symm)
      rw [if_neg hn,zero_mul]
    · simp
  · rw [if_neg he]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : joint u e ≠ i.val := fun h => he (by rw [h]; exact i.property)
    rw [if_neg hn,zero_mul]

def noise (e : ErrorPair n) (w : E H) (z : Square H I) : ℂ :=
  if (if w = 0 then e ≠ 0 else s < size (joint u e)) then blockTerm G u α e w z else 0

lemma ideal (hα : α 0 = 1) (ht : (u 0).tag = 0) (hr : (u 0).rate = 1)
    (z : Square H I) :
    blockTerm G u α 0 0 z = Corners.identity _ _ z := by
  simp only [blockTerm,weightPair,Prod.fst_zero,Prod.snd_zero,hα,star_one,one_mul,Outcome.walk,
    ht,map_zero,add_zero,plusKey,Prod.mk_zero_zero,path_id]
  by_cases he : z.1 = z.2
  · rw [he,mul_comm (_ : ℂ) (star _),star_prod,← Complex.ofReal_pow,Outcome.ncoeff,hr]
    simp
  · simp [Corners.identity,he]


lemma residual (φ : Labels I → ℂ) (hφ : ∀ z, ‖φ z‖ = 1)
    (hα : α 0 = 1) (ht : (u 0).tag = 0) (hr : (u 0).rate = 1)
    (z : Square H I) :
    packet ((Fintype.card (E I) : ℂ)⁻¹ • mixSignal G φ u α b.1)
        (mixSignal G φ u α b.2) z -
      (∑ w, correction G u α b s w z) - Corners.identity _ _ z =
      ∑ e, char e b * ∑ w, noise G u α s e w z := by
  let K := Corners.identity (E H × E I) (E I) z
  have he (w : E H) : (∑ e, char e b * blockTerm G u α e w z) - correction G u α b s w z =
      (∑ e, char e b * noise G u α s e w z) + (if w = 0 then K else 0) := by
    by_cases hw : w = 0
    · subst w
      rw [correction,if_pos rfl,sub_zero,if_pos rfl]
      conv_rhs => rhs; rw [show K = ∑ e : ErrorPair n, if e = 0 then K else 0 by simp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e = 0
      · simp [he,noise,ideal G u α hα ht hr,char,K]
      · simp [noise,he]
    · simp only [correction,noise,hw,if_false,add_zero,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : size (joint u e) ≤ s
      · rw [if_pos h,if_neg (not_lt.mpr h),sub_self,mul_zero]
      · rw [if_neg h,if_pos (lt_of_not_ge h),sub_zero]
  rw [packet_mix _ _ hφ]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp [K]

lemma noise_mass (e : ErrorPair n) (z : Square H I) :
    ‖∑ w, noise G u α s e w z‖^2 = ∑ w, ‖noise G u α s e w z‖^2 := by
  have h (w : E H) (_ : w ∈ Finset.univ) (hw : w ≠ z.1.1.1+z.2.1.1) :
      noise G u α s e w z = 0 := by
    simp [noise,blockTerm,Outcome.walk_support _ _ _ _ _ hw]
  rw [Finset.sum_eq_single _ h (by simp)]
  symm
  exact Finset.sum_eq_single _ (fun w hw h' => by rw [h w hw h',norm_zero]; norm_num) (by simp)

lemma mean_noise :
    (𝔼 x, 𝔼 y, ∑ z, ‖∑ e, char e (x,y) * ∑ w, noise G u α s e w z‖^2) =
    ∑ e, ∑ w, ∑ z, ‖noise G u α s e w z‖^2 := by
  simp_rw [Finset.expect_sum_comm]
  simp_rw [mean_char,noise_mass]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Remove

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped Classical BigOperators ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor
open StabilizerRank
namespace ApproxStabilizerRank.PlaneProof
variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {n : ℕ}

def charge (u : Outcome H I) : ℝ := u.rate * (1000/793)^size u.tag
lemma charge_nonneg (u : Outcome H I) : 0 ≤ charge u :=
  mul_nonneg u.nonneg (by positivity)

lemma size_add (d e : Labels I) : size (d+e) ≤ size d + size e := by
  simp only [size, Prod.fst_add,Prod.snd_add,Pi.add_apply,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold hits
  split_ifs <;> simp_all <;> grind

lemma charge_pair {d e : Outcome H I} {s : ℕ} (h : s < size (d.tag + e.tag)) :
    d.rate * e.rate ≤ charge d * charge e * (793/1000)^s := by
  have hh : (1000/793 : ℝ)^s ≤ (1000/793 : ℝ)^(size d.tag+size e.tag) :=
    pow_le_pow_right₀ (by norm_num) (h.le.trans (size_add _ _))
  calc
    _ = d.rate * e.rate * ((1000/793 : ℝ)^s * (793/1000)^s) := by
      rw [← mul_pow]; norm_num
    _ ≤ d.rate * e.rate * ((1000/793 : ℝ)^(size d.tag+size e.tag) * (793/1000)^s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity))
        (mul_nonneg d.nonneg e.nonneg)
    _ = _ := by rw [pow_add]; unfold charge; ring

def toll (u : Word n → Outcome H I) (α : Word n → ℂ) (e : Word n) :=
  ‖α e‖^2 * charge (u e)

def discount (α : Word n → ℂ) (e : ErrorPair n) :=
  ‖α e.1‖^2 * ‖α e.2‖^2 - if e = 0 then 1 else 0

lemma mass_per_pair (G : E H →ₗ[F] E I) (u : Word n → Outcome H I)
    (α : Word n → ℂ) (s : ℕ) (hα : α 0 = 1) (e : ErrorPair n) :
    (∑ w, ∑ z, ‖noise G u α s e w z‖^2) ≤
      (discount α e + (Fintype.card (E H) : ℝ) * (793/1000)^s *
        (toll u α e.1 * toll u α e.2)) * Fintype.card (Side H I) := by
  let B := (793/1000 : ℝ)^s * (toll u α e.1 * toll u α e.2)
  have hn (i : Word n) : 0 ≤ toll u α i :=
    mul_nonneg (sq_nonneg _) (charge_nonneg _)
  have hb : 0 ≤ B := mul_nonneg (by positivity) (mul_nonneg (hn _) (hn _))
  have hx (w : E H) :
      (∑ z, ‖blockTerm G u α e w z‖^2) =
      ‖α e.1‖^2 * ‖α e.2‖^2 * ((u e.1).rate * (u e.2).rate) * Fintype.card (Side H I) := by
    simp only [blockTerm,weightPair,norm_mul,norm_star,mul_pow,← Finset.mul_sum,
      Outcome.walk_mass, mul_assoc]
  have h (w : E H) : (∑ z, ‖noise G u α s e w z‖^2) ≤
      ((if w = 0 then discount α e else 0) + B) * Fintype.card (Side H I) := by
    by_cases hw : w = 0
    · by_cases he : e = 0
      · simp only [he,hw,noise,discount,hα,Prod.fst_zero,Prod.snd_zero,ne_eq,not_true_eq_false,if_true,if_false,norm_zero,norm_one,one_pow,one_mul,sub_self,zero_add,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,Finset.sum_const_zero]
        exact mul_nonneg hb (by positivity)
      simp only [noise,hw,if_true,he,ne_eq,not_false_eq_true,hx,discount,if_false,sub_zero]
      have hl : (u e.1).rate * (u e.2).rate ≤ 1 :=
        (mul_le_mul (u e.1).unit (u e.2).unit (u e.2).nonneg (by norm_num)).trans (by norm_num)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_of_le_one_right (by positivity) hl).trans (le_add_of_nonneg_right hb)
    · simp only [noise,hw,if_false,zero_add]
      split_ifs with ht
      · rw [hx]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine (mul_le_mul_of_nonneg_left (charge_pair ht) (by positivity)).trans ?_
        unfold B toll
        exact le_of_eq (by ring)
      · simpa using mul_nonneg hb (show (0:ℝ) ≤ Fintype.card (Side H I) by positivity)
  refine (Finset.sum_le_sum fun w _ => h w).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib]
  simp [B,mul_assoc]


lemma total_noise (G : E H →ₗ[F] E I) (u : Word n → Outcome H I)
    (α : Word n → ℂ) (hα : α 0 = 1) (hm : ∑ e, ‖α e‖^2 ≤ 17/16)
    (ht : ∑ e, toll u α e ≤ 17/16) (hh : 26000 ≤ Fintype.card H) :
    (∑ e, ∑ w, ∑ z, ‖noise G u α (3*Fintype.card H) e w z‖^2) ≤
      1/5 * (Fintype.card (Side H I) : ℝ) := by
  have hs : ∑ e, discount α e = (∑ e, ‖α e‖^2)^2 - 1 := by
    unfold discount
    rw [Finset.sum_sub_distrib,Fintype.sum_prod_type]
    simp [sq,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_comm
  have ht' : ∑ e : ErrorPair n, toll u α e.1 * toll u α e.2 = (∑ e, toll u α e)^2 := by
    rw [Fintype.sum_prod_type]
    simp [sq,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_comm
  have hk : (Fintype.card (E H) : ℝ) * (793/1000)^(3*Fintype.card H) ≤ 1/20 := by
    rw [card_E,Nat.cast_pow,Nat.cast_ofNat,pow_mul,← mul_pow]
    have hp := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/500 by norm_num) (Fintype.card H)
    have hq : (20:ℝ) ≤ (1+1/500 : ℝ)^Fintype.card H := by
      linarith [show (26000:ℝ) ≤ Fintype.card H by exact_mod_cast hh]
    rw [le_div_iff₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  refine (Finset.sum_le_sum fun e _ => mass_per_pair G u α (3*Fintype.card H) hα e).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib,hs,← Finset.mul_sum,ht']
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hp : 0 ≤ ∑ e, toll u α e :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (charge_nonneg _)
  have h₁ := pow_le_pow_left₀ hp ht 2
  have h₂ := pow_le_pow_left₀ (by positivity) hm 2
  linarith [mul_le_mul hk h₁ (sq_nonneg _) (by norm_num)]

lemma choose_signs (G : E H →ₗ[F] E I) (u : Word n → Outcome H I)
    (α : Word n → ℂ) (hα : α 0 = 1) (hm : ∑ e, ‖α e‖^2 ≤ 17/16)
    (ht : ∑ e, toll u α e ≤ 17/16) (hh : 26000 ≤ Fintype.card H) :
    ∃ b : ErrorPair n,
      4 * (∑ z, ‖∑ e, char e b * ∑ w, noise G u α (3*Fintype.card H) e w z‖^2) <
        Fintype.card (Side H I) := by
  have h := (mean_noise G u α (3*Fintype.card H)).trans_le (total_noise G u α hα hm ht hh)
  obtain ⟨b,hb⟩ := expect_pick h
  obtain ⟨c,hc⟩ := expect_pick hb
  exact ⟨(b,c), by linarith [show (0:ℝ) < Fintype.card (Side H I) by positivity]⟩

lemma amp_bound (G : E H →ₗ[F] E I) (φ : Labels I → ℂ) (hφ : ∀ z, ‖φ z‖ = 1)
    (u : Word n → Outcome H I) (α : Word n → ℂ) (hα : α 0 = 1) (hm : ∑ e, ‖α e‖^2 ≤ 17/16)
    (ht : ∑ e, toll u α e ≤ 17/16) (hz : (u 0).tag = 0) (hr : (u 0).rate = 1)
    {r : ℕ} (hprice : ∀ c : ℂ, ∀ b : Word n, Admitted (c • mixSignal G φ u α b) r)
    (hh : 26000 ≤ Fintype.card H) (hi : Fintype.card I = 92 * Fintype.card H)
    (hw : ∀ w, w ≠ 0 → (40 : ℝ) * Fintype.card H ≤ wt (G w)) :
    (Fintype.card H : ℝ) / 4 - 3200 < Real.logb 2 r := by
  obtain ⟨b,hb⟩ := choose_signs G u α hα hm ht (by omega)
  have hp : Admitted ((1 : ℂ) • mixSignal G φ u α b.2) r := hprice 1 b.2
  rw [one_smul] at hp
  apply frame_bound (hprice (Fintype.card (E I) : ℂ)⁻¹ b.1) hp G hw
    (correction G u α b (3*Fintype.card H)) _ _ hh
  · simp_rw [residual G u α b _ φ hφ hα hz hr]
    exact hb
  · funext z
    simp [correction]
  · intro w h
    obtain ⟨D,ft,d,c,h',hc⟩ := correction_cheap G u α b (3*Fintype.card H) w h
    exact ⟨D,ft,d,c,h',hc.trans (sparse_bound hi)⟩

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped Classical BigOperators ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor
open StabilizerRank
namespace ApproxStabilizerRank.PlaneProof
variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {n : ℕ}
open MagicAverage

lemma re_omega : ω.re = Real.sqrt 2 / 2 := by
  rw [ω,Complex.exp_re]
  norm_num [Complex.div_ofReal_re, Complex.div_ofReal_im, Real.cos_pi_div_four]

lemma omega_pm :
    ‖1+ω‖^2 = 2 + Real.sqrt 2 ∧ ‖1-ω‖^2 = 2 - Real.sqrt 2 := by
  have h := norm_ω
  have hs : ‖ω‖^2 = 1 := by rw [h,one_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.add_im, Complex.sub_im, Complex.one_im,re_omega] at hs ⊢
  constructor <;> nlinarith

lemma omegane : 1+ω ≠ 0 := by
  intro h
  have hh := omega_pm.1
  rw [h,norm_zero] at hh
  nlinarith [Real.sqrt_nonneg 2]

def leak (e : F) : ℂ := (1 + signF e * ω)/(1+ω)

@[simp] lemma leak_zero : leak 0 = 1 := by simp [leak,div_self omegane]
lemma leak_one : ‖leak 1‖^2 ≤ 43/250 := by
  rw [leak,sign_one,neg_one_mul,← sub_eq_add_neg,norm_div,div_pow,omega_pm.1,omega_pm.2]
  apply (div_le_iff₀ (by positivity)).mpr
  have h : (414:ℝ)/293 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  linarith

lemma leak_le (e : F) : ‖leak e‖^2 ≤ 1 := by
  rcases two_cases e with rfl|rfl
  · simp
  · exact leak_one.trans (by norm_num)

def quad (g x y t : F) : Word 4 := ![x+g,y+g,x+y+g,t]
def phase (g : F) : ℂ := ω ^ (3*g.val)
def bitOr (x y : F) := x + y + x*y
def factor (x y : F) := iph (bitOr x y)

lemma phase_norm1 (g : F) : ‖phase g‖ = 1 := by simp [phase,norm_ω]
lemma factor_norm (x y : F) : ‖factor x y‖ = 1 := by simp [factor,iph]

def Tbit (a : F) : ℂ := if a = 1 then ω else 1

lemma Tbit_mul (x y g : F) :
    Tbit (x+g) * Tbit (y+g) * Tbit (x+y+g) =
      phase g * factor x y * signF (g*bitOr x y) := by
  have h4 : ω ^ 4 = -1 := by rw [show 4 = 2*2 from rfl,pow_mul,ω_sq,Complex.I_sq]
  rcases two_cases x with rfl|rfl <;> rcases two_cases y with rfl|rfl <;>
    rcases two_cases g with rfl|rfl <;>
    simp only [Tbit,phase,factor,iph,bitOr,show (1:F)+1 = 0 from double_zero 1,
      zero_add,add_zero,one_mul,mul_one,zero_mul,mul_zero,sign_zero,sign_one,
      show (1:F).val = 1 by decide,show (0:F).val = 0 by decide] <;>
    norm_num [← ω_sq] <;> first | ring1 | linear_combination ω * h4


def tx (e : Word 4) : F := e 0 + e 2
def ty (e : Word 4) : F := e 1 + e 2
def tz (e : Word 4) : F := e 0 + e 1 + e 2
def lead (e : Word 4) (g : F) : ℂ :=
  leak (e 3) * phase g * signF (tz e * g)

lemma lead_norm (e : Word 4) (g : F) : ‖lead e g‖^2 = ‖leak (e 3)‖^2 := by
  simp [lead,norm_mul,phase_norm1]

def gain : ℂ := (1+ω) / (Real.sqrt 2 : ℂ)^4
lemma gain_ne : gain ≠ 0 := div_ne_zero omegane (pow_ne_zero _ (by
  exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)))

def readout (e : Word 4) (g x y t : F) : ℂ :=
  ∏ j, signF (e j * quad g x y t j) * bitT (asBool (quad g x y t j))

lemma read_eval (e : Word 4) (g x y t : F) :
    readout e g x y t = ((phase g * factor x y) / (Real.sqrt 2 : ℂ)^4) *
      signF (tz e * g + ((g+tx e)*x + (g*x+(g+ty e))*y)) *
      (signF (e 3*t) * Tbit t) := by
  have hb (x : F) : bitT (asBool x) = Tbit x / (Real.sqrt 2 : ℂ) := by
    rcases two_cases x with rfl|rfl <;> simp [bitT,Tbit]
  have he : e 0 * (x+g) + (e 1 * (y+g) + (e 2 * (x+y+g) + e 3*t)) =
      (tx e * x + ty e * y) + tz e * g + e 3*t := by unfold tx ty tz; ring
  have hh : g*bitOr x y + ((tx e * x + ty e * y) + tz e * g + e 3*t) =
      (tz e * g + ((g+tx e)*x + (g*x+(g+ty e))*y)) + e 3*t := by unfold bitOr; ring
  rw [readout,Finset.prod_mul_distrib,← sign_sum]
  simp only [Fin.sum_univ_succ,Fin.prod_univ_succ,quad,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.prod_empty,Finset.sum_empty,hb,mul_one,add_zero]
  erw [he]
  have ht := Tbit_mul x y g
  conv_rhs => rw [mul_assoc]
  rw [show signF (tz e * g + ((g+tx e)*x + (g*x+(g+ty e))*y)) *
      (signF (e 3*t) * Tbit t) =
      signF (g*bitOr x y) * signF ((tx e*x+ty e*y)+tz e*g+e 3*t) * Tbit t by
        rw [← mul_assoc,← sign_add,← sign_add,hh]]
  conv_rhs => rw [← mul_assoc,← mul_assoc,div_mul_eq_mul_div,← ht]
  ring

lemma quad_sum (e : Word 4) (g x y : F) :
    ∑ t, readout e g x y t = gain * lead e g * factor x y *
      (signF ((g+tx e)*x) * signF ((g*x+(g+ty e))*y)) := by
  simp only [read_eval,← Finset.mul_sum]
  rw [sumF]
  have h0 : Tbit 0 = 1 := by simp [Tbit]
  have h1 : Tbit 1 = ω := by simp [Tbit]
  simp only [h0,h1,mul_zero,mul_one,sign_zero,lead,gain,leak,sign_add]
  field_simp [omegane]

def shift4 (i : Fin 4) (e : Word 4) : Word 4 :=
  fun j => e (Equiv.swap 3 i j)
def fee (e : Word 4) : ℝ := ‖leak (e 3)‖^2 * (1000/793)^hits (tx e) (ty e)

lemma fee_nonneg (e : Word 4) : 0 ≤ fee e := by unfold fee; positivity

lemma fee_mean (e : Word 4) : (𝔼 j, fee (shift4 j e)) ≤ 1 := by
  by_cases he : e = 0
  · simp [he,fee,hits,tx,ty,shift4]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hi' := (two_cases (e i)).resolve_left hi
  have h (j : Fin 4) : fee (shift4 j e) ≤ (1000/793) - (if j = i then 828/793 else 0) := by
    have hh : (1000/793 : ℝ)^hits (tx (shift4 j e)) (ty (shift4 j e)) ≤ 1000/793 := by
      unfold hits
      split_ifs <;> norm_num
    unfold fee
    have ho : shift4 j e 3 = e j := by simp [shift4]
    rw [ho]
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
    by_cases hj : j=i
    · rw [hj,if_pos rfl,hi']
      linarith [leak_one]
    rw [if_neg hj]
    linarith [leak_le (e j)]
  refine (Finset.expect_le_expect fun j _ => h j).trans ?_
  rw [Finset.expect_eq_sum_div_card,Finset.sum_sub_distrib]
  norm_num

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped Classical BigOperators ComplexConjugate
open OAI.NumberTheory.Transcendence.Tensor
open StabilizerRank
namespace ApproxStabilizerRank.PlaneProof
variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {n : ℕ}
open MagicAverage

variable (G : E H →ₗ[F] E I) (p : I × Fin 4 ≃ Fin n)

def group4 (p : I × Fin 4 ≃ Fin n) (k : I → Fin 4) : I × Fin 4 ≃ Fin n :=
  (Equiv.prodCongrRight (fun i => Equiv.swap (3:Fin 4) (k i))).trans p

def chunks (p : I × Fin 4 ≃ Fin n) (e : Word n) (i : I) : Word 4 :=
  fun j => e (p (i,j))

def filtered (G : E H →ₗ[F] E I) (p : I × Fin 4 ≃ Fin n)
    (e : Word n) : Outcome H I where
  tag := (fun i => tx (chunks p e i),fun i => ty (chunks p e i))
  coeff := fun a => ∏ i, lead (chunks p e i) (G a i)
  rate := ∏ i, ‖leak (chunks p e i 3)‖^2
  ncoeff := by
    intro a
    simp only [norm_prod,← Finset.prod_pow,lead_norm]
  unit := by
    exact Finset.prod_le_one (fun _ _ => sq_nonneg _) fun _ _ => leak_le _

lemma filtered_zero : (filtered G p 0).tag = 0 ∧ (filtered G p 0).rate = 1 := by
  simp [filtered,chunks,tx,ty]
  rfl

lemma filtered_fee (k : I → Fin 4) (e : Word n) :
    charge (filtered G (group4 p k) e) = ∏ i, fee (shift4 (k i) (chunks p e i)) := by
  simp only [charge,filtered,size,fee,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rfl

include p in
lemma choose_order (α : Word n → ℂ) (h : ∑ e, ‖α e‖^2 ≤ 17/16) :
    ∃ q : I × Fin 4 ≃ Fin n, ∑ e, toll (filtered G q) α e ≤ 17/16 := by
  have hc (e : Word n) :
      (𝔼 k : I → Fin 4, charge (filtered G (group4 p k) e)) ≤ 1 := by
    simp_rw [filtered_fee]
    rw [expect_pi (fun i j => fee (shift4 j (chunks p e i)))]
    exact Finset.prod_le_one (fun _ _ => Finset.expect_nonneg fun _ _ => fee_nonneg _)
      fun i _ => fee_mean _
  have he : (𝔼 k : I → Fin 4, ∑ e, toll (filtered G (group4 p k)) α e) ≤ 17/16 := by
    rw [Finset.expect_sum_comm]
    refine le_trans (Finset.sum_le_sum (fun e _ => ?_)) h
    unfold toll
    rw [← Finset.mul_expect]
    exact mul_le_of_le_one_right (sq_nonneg _) (hc e)
  obtain ⟨k,hk⟩ := expect_pick he
  exact ⟨group4 p k,hk⟩



def feed : (Input H I × E I) →ₗ[F] Word n where
  toFun z j :=
    let i := (p.symm j).1
    quad (G z.1.1 i) (z.1.2.1 i) (z.1.2.2 i) (z.2 i) (p.symm j).2
  map_add' x y := by
    ext j
    obtain ⟨⟨i,a⟩,rfl⟩ := p.surjective j
    fin_cases a <;> simp [quad,add_assoc,add_comm,add_left_comm]
  map_smul' c x := by
    ext j
    obtain ⟨⟨i,a⟩,rfl⟩ := p.surjective j
    fin_cases a <;> simp [quad,mul_add]

lemma feed_apply (z : Input H I) (t : E I) (i : I) (j : Fin 4) :
    feed G p (z,t) (p (i,j)) =
     quad (G z.1 i) (z.2.1 i) (z.2.2 i) (t i) j := by simp [feed]

def common (z : Labels I) := ∏ i, factor (z.1 i) (z.2 i)
lemma common_norm (z : Labels I) : ‖common z‖ = 1 := by simp [common,norm_prod,factor_norm]

lemma read_product (e : Word n) (z : Input H I) (t : E I) :
    signF (dotF e (feed G p (z,t))) * T n (asBits n (feed G p (z,t))) =
    ∏ i, readout (chunks p e i) (G z.1 i) (z.2.1 i) (z.2.2 i) (t i) := by
  rw [dot_def,sign_sum,T,← Finset.prod_mul_distrib,← Equiv.prod_comp p,
    Fintype.prod_prod_type]
  simp only [readout,chunks,asBits_apply,feed_apply]

lemma feed_sum (e : Word n) (z : Input H I) :
    (∑ t, signF (dotF e (feed G p (z,t))) * T n (asBits n (feed G p (z,t)))) =
    gain ^ Fintype.card I * (filtered G p e).signal G common z := by
  simp_rw [read_product]
  rw [← Fintype.prod_sum (fun i t =>
    readout (chunks p e i) (G z.1 i) (z.2.1 i) (z.2.2 i) t)]
  simp only [quad_sum,Outcome.signal,filtered,common,twistKey,plusKey,Pi.add_apply,mix,
    dot_def,sign_sum,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,mul_assoc]


lemma feed_gather (v : QState n) (b : Word n) (z : Input H I) :
    gather (feed G p) (twisted v b) z =
      gain ^ Fintype.card I * mixSignal G common (filtered G p) (ampT v) b z := by
  unfold gather mixSignal
  simp_rw [twist_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum,feed_sum,mul_left_comm]

lemma filter_price (v : QState n) (c : ℂ) (b : Word n) :
    Admitted (c • mixSignal G common (filtered G p) (ampT v) b) (stabRank v) := by
  have he : c • mixSignal G common (filtered G p) (ampT v) b =
      (fun z => c * (gain^Fintype.card I)⁻¹ * gather (feed G p) (twisted v b) z) := by
    funext z
    rw [Pi.smul_apply,smul_eq_mul,feed_gather,mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ gain_ne)]
  rw [he]
  intro a d ht
  exact admit_gather (twisted v b) (feed G p) (c*(gain^Fintype.card I)⁻¹) _ (rank_twist v b) ht

include p in
lemma quadruple (H : Type) [Fintype H] (v : QState n)
    (hv : ∑ x, star (T n x) * v x = 1)
    (he : ∑ x, ‖v x - T n x‖^2 ≤ 1/16)
    (hi : Fintype.card I = 92 * Fintype.card H)
    (hh : 26000 ≤ Fintype.card H) :
    (Fintype.card H : ℝ) / 4 - 3200 < Real.logb 2 (stabRank v) := by
  obtain ⟨G,hw⟩ := code_exists H I hi
  have h0 := (ampT_0 v).trans hv
  have hm := ampT_bound v h0 he
  obtain ⟨q,hq⟩ := choose_order G p (ampT v) hm
  obtain ⟨hz,hr⟩ := filtered_zero G q
  exact amp_bound G common common_norm (filtered G q) (ampT v) h0 hm hq hz hr
    (filter_price G q v) hh hi hw

lemma block_1472 (N : ℕ) (hN : 368 * 26000 ≤ N) (hd : 368 ∣ N)
    (v : QState N) (hv : ∑ x, star (T N x) * v x = 1)
    (he : ∑ x, ‖v x - T N x‖^2 ≤ 1/16) :
    (2 : ℝ) ^ ((N:ℝ)/1472) ≤ (2 : ℝ) ^ (3200:ℕ) * stabRank v := by
  obtain ⟨h,rfl⟩ := hd
  let p : Fin (92*h) × Fin 4 ≃ Fin (368*h) :=
    Fintype.equivOfCardEq (by simp; omega)
  have hb := quadruple p (Fin h) v hv he (by simp) (by simp;omega)
  rw [Fintype.card_fin] at hb
  have hL : 26000 ≤ h := by omega
  have hp : (0:ℝ) < stabRank v := by
    by_contra! hz
    have hz' := le_antisymm hz (Nat.cast_nonneg _)
    rw [hz',Real.logb_zero] at hb
    linarith [show (26000:ℝ) ≤ h by exact_mod_cast hL]
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  rw [Real.logb_rpow (by norm_num) (by norm_num),Real.logb_mul (by positivity) hp.ne',
    Real.logb_pow]
  push_cast
  norm_num
  linarith

end ApproxStabilizerRank.PlaneProof
end

open StabilizerRank ApproxStabilizerRank
open scoped BigOperators

-- At zero qubits the only coordinate is a multiple of the empty stabilizer.
private lemma rank_pos_empty (ψ : QState 0) (hne : ψ (fun _ => false) ≠ 0) :
    1 ≤ stabRank ψ := by
  unfold stabRank
  apply le_csInf
  · refine ⟨1, fun _ => ψ (fun _ => false), fun _ => zeroState 0, ?_, ?_⟩
    · intro j
      refine ⟨1, ⟨one_mem _, ?_⟩, ?_⟩
      · intro P hP
        simpa using hP
      · simp
    · intro x
      have hx : x = (fun _ => false) := Subsingleton.elim _ _
      simp [hx, zeroState]
  · rintro (_ | r) ⟨c, φ, _, h⟩
    · exact (hne (by simpa using h (fun _ => false))).elim
    · exact Nat.succ_pos _

theorem solution (n : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) (h₁ : δ < 1) :
    ∀ ψ : QState n,
      (∑ x : Bits n, ‖ψ x -
        (∏ j : Fin n, ((if x j then Complex.exp (Complex.I * (Real.pi : ℂ) / 4)
                         else (1 : ℂ)) / (Real.sqrt 2 : ℂ)))‖ ^ 2) ≤ δ ^ 2 →
      (1 - δ ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 1472) ≤ (stabRank ψ : ℝ) := by
  intro ψ hψ
  have hp : 0 < 1 - δ ^ 2 := by nlinarith
  by_cases hn : n = 0
  · subst n
    have hne : ψ (fun _ => false) ≠ 0 := by
      intro hz
      have h := Finset.single_le_sum (f := fun x : Bits 0 => ‖ψ x - (1 : ℂ)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (fun _ => false))
      simp only [Finset.univ_eq_empty, Finset.prod_empty] at hψ
      have hc := h.trans hψ
      simp only [hz, zero_sub, norm_neg, norm_one, one_pow] at hc
      exact (not_le_of_gt (sub_pos.mp hp)) hc
    have hr : (1 : ℝ) ≤ stabRank ψ := by exact_mod_cast rank_pos_empty ψ hne
    rw [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    exact le_trans (sub_le_self _ (sq_nonneg _)) hr
  let N₀ := 368 * 26000
  let F : ℝ := 2 ^ (3200:ℕ)
  have hF : 0 < F := by unfold F; positivity
  let A := (1 - δ ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 1472)
  have hA : 0 < A := by unfold A; positivity
  let r : ℝ := stabRank ψ
  have hr : 0 ≤ r := Nat.cast_nonneg _
  change A ≤ r
  by_contra! hbad
  have hratio : r / A < 1 := (div_lt_one hA).2 hbad
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (F * 17) by positivity) hratio
  -- Use a multiple large enough for both the spectral estimate and the strict gap.
  let k := 368 * (N₀ + j + 1)
  have hk : 0 < k := by unfold k; omega
  have hN : N₀ ≤ n * k :=
    le_trans (show N₀ ≤ k by unfold k; omega) (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn))
  have hd : 368 ∣ n * k := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨v, hv, he, hc⟩ := clifford_averaging_tensor_power n δ hδ h₁ ψ hψ k hk
  have hb := PlaneProof.block_1472 (n * k) hN hd v hv he
  have hpow : A ^ k ≤ (F * 17) * r ^ k := by
    unfold A
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Nat.cast_mul, mul_div_right_comm] at hb
    have ht := mul_le_mul_of_nonneg_left hb (pow_nonneg hp.le k)
    change (1 - δ ^ 2) ^ k * (stabRank v : ℝ) ≤ 17 * r ^ k at hc
    refine ht.trans ?_
    change (1 - δ ^ 2) ^ k * (F * (stabRank v : ℝ)) ≤ (F * 17) * r ^ k
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left hc hF.le
  have hsmall : (r / A) ^ k < 1 / (F * 17) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (div_nonneg hr hA.le) hratio.le
      (show j ≤ k by unfold k; omega)) hj
  rw [div_pow, div_lt_div_iff₀ (pow_pos hA k) (by positivity : (0 : ℝ) < F * 17)] at hsmall
  rw [mul_comm (r ^ k), one_mul] at hsmall
  exact (not_lt_of_ge hpow) hsmall
