-- Prove2me | solution 1 for ApproxStabilizerRank.filtered_triangle_block_bound
-- status  : ACCEPTED   (prove)
-- author  : @wdaochen
-- created : 2026-12-16T04:00:58.270516+00:00
-- url     : https://prove2.me/submissions/9cb318eb-5c1c-439e-9e9a-a2323c045bc7

import Theorems.hex_5e.hex_e7.Thm_ApproxStabilizerRank_bell_triangle_price
import Theorems.hex_29.hex_83.Thm_ATG_integral_label_bound
import Theorems.hex_2d.hex_33.Thm_ApproxStabilizerRank_weighted_exchange_cover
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
open scoped Classical BigOperators ComplexConjugate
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


end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp

variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}

def ones (x : E A) := Fintype.card {i // x i = 1}


abbrev Tag := Word 6
def parity (x : E A) := ∑ i, x i
def extend (x : Word n) (a : F) : Word (n+1) := Fin.snoc (α:=fun _ => F) x a
def init (x : Word (n+1)) : Word n := fun i => x i.castSucc

@[simp] lemma init_extend (x : Word n) (a : F) : init (extend x a) = x := by
  ext i
  simp [init,extend]
@[simp] lemma end_extend (x : Word n) (a : F) : extend x a (Fin.last n) = a := by
  simp [extend]
def tagR (e : Word 7) : Tag := fun i => e i.castSucc + e (Fin.last 6)
def tagF (e : Word 8) : Tag := tagR (init e)

lemma tagR_add (e f : Word 7) : tagR (e+f) = tagR e + tagR f := by
  ext i; simp only [tagR,Pi.add_apply]; ac_rfl
lemma tagF_add (e f : Word 8) : tagF (e+f) = tagF e + tagF f :=
  tagR_add _ _


abbrev Mask (J : Type) := E J × E J
abbrev Msg (J : Type) := (J → Tag) × (J → Tag)
def screen (x : F) (t : Tag) : Tag := if x = 1 then t else 0
def visible (m : Mask J) (d : Msg J) : Msg J :=
  (fun i => screen (m.1 i) (d.1 i),fun i => screen (m.2 i) (d.2 i))


abbrev Bundle := Fin 7 ⊕ Fin 8 ⊕ Fin 8
abbrev Slots (J K : Type) := (J × Bundle) ⊕ K

def row (x : E (Slots J K)) (i : J) : E Bundle := fun j => x (.inl (i,j))
def rawPart (z : E Bundle) : Word 7 := fun i => z (.inl i)
def pairPart (z : E Bundle) : Word 8 :=
  fun i => z (.inr (.inl i)) + z (.inr (.inr i))

def packTag (x : E (Slots J K)) : Msg J :=
  ((fun i => tagR (rawPart (row x i))),(fun i => tagF (pairPart (row x i))))

def pass (x : E (Slots J K)) := ∀ i, parity (pairPart (row x i)) = 0

lemma pairPart_add (z w : E Bundle) : pairPart (z+w) = pairPart z + pairPart w := by
  ext i; simp only [pairPart,Pi.add_apply]; ac_rfl

lemma packTag_add (x y : E (Slots J K)) :
    packTag (x+y) = packTag x + packTag y := by
  apply Prod.ext
  · exact funext fun i => tagR_add (rawPart (row x i)) (rawPart (row y i))
  · refine funext fun i => ?_
    change tagF (pairPart (row x i + row y i)) = _
    rw [pairPart_add,tagF_add]
    rfl

lemma pass_add {x y : E (Slots J K)} (hx : pass x) (hy : pass y) : pass (x+y) := by
  intro i
  change parity (pairPart (row x i + row y i)) = 0
  rw [pairPart_add,show ∀ a b : Word 8, parity (a+b) = parity a + parity b by
    intro a b; simp [parity,Finset.sum_add_distrib],hx i,hy i,zero_add]


end Sharp
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp

variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}
open MagicAverage

def seven (x y : Word 3) : Word 7 :=
  ![x 0+x 1+x 2+y 1,
    x 0+x 1+y 0+y 2,
    x 0+x 2+y 0,
    x 0+y 0+y 1+y 2,
    x 1+x 2+y 0+y 1,
    x 1+y 1+y 2,
    x 2+y 2]

def px (d : Tag) : Word 3 := ![d 0+d 1+d 2+d 3,d 0+d 1+d 4+d 5,d 0+d 2+d 4]
def py (d : Tag) : Word 3 := ![d 1+d 2+d 3+d 4,d 0+d 3+d 4+d 5,d 1+d 3+d 5]

lemma seven_add (x y x' y' : Word 3) : seven (x+x') (y+y') = seven x y + seven x' y' := by
  ext i
  fin_cases i <;> simp [seven] <;> ac_rfl

lemma px_add (d e : Tag) : px (d+e) = px d + px e := by
  ext i
  fin_cases i <;> simp [px] <;> ac_rfl

lemma py_add (d e : Tag) : py (d+e) = py d + py e := by
  ext i
  fin_cases i <;> simp [py] <;> ac_rfl

lemma dot_seven_aux (d : Tag) (x y : Word 3) :
    dotF (extend d 0) (seven x y) = dotF (px d) x + dotF (py d) y := by
  rw [dot_def, Fin.sum_univ_castSucc,end_extend]
  simp only [extend,Fin.snoc_castSucc,dot_def]
  simp [px,py,seven,Fin.sum_univ_succ,Fin.castSucc_succ]
  ring

def weight (x : Word n) : ℕ := ∑ i, (x i).val

lemma weight_seven (x y : Word 3) :
    (weight (seven x y), dotF x y) ∈
      ([(0,0),(2,1),(4,0),(6,1)] : List (ℕ × F)) := by
  have h : ∀ a b c d e f : F,
      (weight (seven ![a,b,c] ![d,e,f]),dotF ![a,b,c] ![d,e,f]) ∈
        ([(0,0),(2,1),(4,0),(6,1)] : List (ℕ × F)) := by
    decide +kernel
  have he (z : Word 3) : ![z 0,z 1,z 2] = z := by
    ext i
    fin_cases i <;> rfl
  simpa only [he] using h (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)


def invBit (a : F) : Word n := fun _ => a

lemma weight_parity (x : Word n) : (weight x : F) = parity x := by
  simp [weight,parity,F]

lemma seven_even (x y : Word 3) : parity (seven x y) = 0 := by
  rw [← weight_parity]
  have h := weight_seven x y
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩ <;> rw [a] <;> decide

lemma dot_inv (a : F) (x : Word n) : dotF x (invBit a) = parity x * a := by
  rw [dot_def,parity,Finset.sum_mul]
  rfl

lemma dot_seven (e : Word 7) (x y : Word 3) :
    dotF e (seven x y) = dotF (px (tagR e)) x + dotF (py (tagR e)) y := by
  have he : e = extend (tagR e) 0 + invBit (e (Fin.last 6)) := by
    ext i
    cases i using Fin.lastCases <;>
      simp only [Pi.add_apply,extend,invBit,Fin.snoc_castSucc,Fin.snoc_last,zero_add,
        tagR,add_assoc,double_zero,add_zero]
  conv_lhs => rw [he,dot_add,LinearMap.add_apply,dot_comm (invBit _),dot_inv,seven_even,
    zero_mul,add_zero,dot_seven_aux]

def rawBits (g : F) (x y : Word 3) : Word 7 := seven x y + invBit g
def evenBits (b : F) (x y : Word 3) : Word 8 := extend (seven x y) 0 + invBit b

lemma invBit_add (a b : F) : (invBit (n:=n) (a+b)) = invBit a + invBit b := rfl

lemma rawBits_add (a b : F) (x y u v : Word 3) :
    rawBits (a+b) (x+u) (y+v) = rawBits a x y + rawBits b u v := by
  simp only [rawBits,seven_add,invBit_add]
  ac_rfl

lemma evenBits_add (a b : F) (x y u v : Word 3) :
    evenBits (a+b) (x+u) (y+v) = evenBits a x y + evenBits b u v := by
  have he (w z : Word 7) : extend (w+z) 0 = extend w 0 + extend z 0 := by
    ext i
    cases i using Fin.lastCases <;>
      simp only [Pi.add_apply,extend,Fin.snoc_castSucc,Fin.snoc_last,zero_add]
  simp only [evenBits,seven_add,he,invBit_add]
  ac_rfl

lemma dot_even (e : Word 8) (b : F) (x y : Word 3) :
    dotF e (evenBits b x y) =
      (dotF (px (tagF e)) x + dotF (py (tagF e)) y) + parity e*b := by
  rw [evenBits,map_add,dot_inv,tagF,← dot_seven,dot_def,Fin.sum_univ_castSucc,end_extend,
    mul_zero,add_zero]
  simp only [extend,Fin.snoc_castSucc,init,dot_def]

lemma weight_flip (x : Word n) :
    weight (x+invBit 1) = n - weight x := by
  have h : weight (x+invBit 1)+weight x = n := by
    unfold weight
    rw [← Finset.sum_add_distrib]
    have he (i : Fin n) : (x i + (1:F)).val + (x i).val = 1 := by
      change (x i + 1).val + (x i).val = 1
      rcases two_cases (x i) with h|h <;> rw [h] <;> decide
    simp only [Pi.add_apply,invBit,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id]
  omega

lemma weight_extend (x : Word n) : weight (extend x 0) = weight x := by
  rw [weight,Fin.sum_univ_castSucc,end_extend]
  simp only [extend,Fin.snoc_castSucc,weight,ZMod.val_zero,add_zero]


lemma root4 : ω^4 = -1 := by rw [show 4 = 2*2 from rfl,pow_mul,ω_sq,Complex.I_sq]
lemma root8 : ω^8 = 1 := by rw [show 8 = 4*2 from rfl,pow_mul,root4];norm_num

lemma seven_sign (x y : Word 3) : (ω^weight (seven x y))^2 = signF (dotF x y) := by
  have h := weight_seven x y
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rw [a,b] <;> norm_num [show ω^6 = ω^4 * ω^2 from pow_add ω 4 2,root4,ω_sq,Complex.I_sq]

lemma weight_le (x : Word n) : weight x ≤ n := by
  have hh : weight x ≤ ∑ _i : Fin n, 1 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases two_cases (x i) with h|h <;> rw [h] <;> decide
  simpa using hh

lemma raw_phase (g : F) (x y : Word 3) : ω ^ weight (rawBits g x y) =
    ω ^ weight (seven x y) * ω ^ (7*g.val) * signF (g * dotF x y) := by
  rcases two_cases g with rfl|rfl
  · simp [rawBits,show invBit (n:=7) 0 = 0 from rfl]
  rw [rawBits,weight_flip,show (1:F).val = 1 from rfl,mul_one,one_mul]
  have hn : ω ≠ 0 := by intro h;simpa [h] using norm_ω
  apply mul_left_cancel₀ (pow_ne_zero (weight (seven x y)) hn)
  rw [← pow_add,Nat.add_sub_of_le (weight_le _)]
  have h : (ω^weight (seven x y))^2 * signF (dotF x y) = 1 := by rw [seven_sign,sign_sq]
  linear_combination -(ω^7)*h

lemma same_phase (b : F) (x y : Word 3) :
    (ω ^ weight (evenBits b x y))^2 = signF (dotF x y) := by
  rcases two_cases b with rfl|rfl
  · simp [evenBits,show invBit (n:=8) 0 = 0 from rfl,weight_extend,seven_sign]
  rw [evenBits,weight_flip,weight_extend]
  have h : weight (seven x y) ≤ 8 := (weight_le _).trans (by norm_num)
  have hs := congrArg (fun z : ℂ => z^2)
    (show ω ^ weight (seven x y) * ω^(8-weight (seven x y)) = 1 by
      rw [← pow_add,Nat.add_sub_of_le h,root8])
  simp only [mul_pow,seven_sign,one_pow] at hs
  exact mul_left_cancel₀ (sign_nonzero _) (hs.trans (sign_sq _).symm)

lemma even_phase (g b : F) (x y : Word 3) :
    ω ^ weight (evenBits (g+b) x y) * ω ^ weight (evenBits b x y) =
    signF (dotF x y) * signF (g * dotF x y) := by
  rcases two_cases g with rfl|rfl
  · rw [zero_add,zero_mul,sign_zero,mul_one,← sq,same_phase]
  rw [one_mul,sign_sq]
  have he : evenBits (1+b) x y = evenBits b x y + invBit 1 := by
    rw [add_comm 1,evenBits,evenBits,invBit_add,add_assoc]
  rw [he,weight_flip,← pow_add,Nat.sub_add_cancel (weight_le _),root8]


def gate (d : Tag) (g : F) (x y : Word 3) :=
  signF (dotF (px d) x + dotF (py d) y + g * dotF x y)

def sample (e x : Word n) : ℂ := signF (dotF e x) * ω ^ weight x

def headR (e : Word 7) (g : F) : ℂ := signF (parity e * g) * ω^(7*g.val)

lemma sampleR (e : Word 7) (g : F) (x y : Word 3) :
    sample e (rawBits g x y) = headR e g * ω ^ weight (seven x y) * gate (tagR e) g x y := by
  rw [sample,raw_phase,rawBits,map_add,dot_seven,dot_inv]
  simp only [headR,gate,sign_add]
  ring

def headF (r s : Word 8) (g : F) : ℂ :=
  if parity (r+s) = 0 then signF (parity r * g) else 0

lemma sampleF (r s : Word 8) (g : F) (x y : Word 3) :
    (∑ b : F, sample r (evenBits (g+b) x y) * sample s (evenBits b x y)) =
      2 * headF r s g * signF (dotF x y) * gate (tagF (r+s)) g x y := by
  have hp : parity (r+s) = parity r + parity s := by simp [parity,Finset.sum_add_distrib]
  have he (b : F) : sample r (evenBits (g+b) x y) * sample s (evenBits b x y) =
      signF (parity (r+s)*b) * (signF (parity r*g) * signF (dotF x y) *
        gate (tagF (r+s)) g x y) := by
    rw [sample,sample,mul_mul_mul_comm,even_phase,dot_even,dot_even,gate,hp,tagF_add,
      px_add,py_add,dot_add,dot_add,LinearMap.add_apply,LinearMap.add_apply]
    simp only [sign_add,mul_add,add_mul]
    ring
  simp_rw [he]
  rw [← Finset.sum_mul,sumF,mul_zero,mul_one,sign_zero]
  rcases two_cases (parity (r+s)) with h|h <;> simp [headF,h] <;> ring

end Sharp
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

def channel (m : E I) (z : (E I × E I) × (E I × E I)) : ℂ :=
  (if z.1.1 = mux m z.2.1 z.2.2 then 1 else 0) *
    (if z.1.2 = mux m z.2.2 z.2.1 then 1 else 0)

lemma bits_F : bits F = 1 := by simp [bits_eq,F,ZMod.card]

abbrev Side (H I : Type) := (E H × E I) × E I
abbrev Square (H I : Type) := Side H I × Side H I

def path (m : E I) (w : E H) (d : Labels I) (z : Square H I) : ℂ :=
  (if z.1.1.1+w = z.2.1.1 then 1 else 0) *
  channel m ((z.1.1.2+d.2,z.1.2+d.2),(z.2.1.2,z.2.2)) *
  signF (dotF d.1 z.1.1.2) * signF (dotF d.1 z.1.2)

lemma grid_wire (a b : Plane) (X : Type) [Finite X] :
    GridPrice (Layout.wire a b X) (wire X ℂ) (dist a b * bits X) :=
  GridPrice.of_tp (tp_wire a b X) fun _ => Gauss.ite _ Gauss.one Gauss.zero

def packet (f g : Input H I → ℂ) : Square H I → ℂ :=
  joinFaces (entries (slices f)) (entries (slices g))

def Admitted (f : Input H I → ℂ) (r : ℕ) : Prop :=
  ∀ {a b : Plane}, Triangle a b 0 (28/53) →
    GridPrice (face a b 0 (E H × E I) (E I) (Labels I)) (entries (slices f))
      (2 * (Fintype.card I : ℝ) + 28/53 * Fintype.card H + (1+28/53) * Real.logb 2 r)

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



def plusKey (_ : E I) (d : Labels I) : Labels I := d

def twistKey (m : E I) (d : Labels I) (z : Labels I) : ℂ :=
  signF (dotF (plusKey m d).1 z.1) *
    signF (dotF (mix m z.1 + (plusKey m d).2) z.2)

lemma twistKey_pair (m k : E I) (d e z : Labels I) :
    twistKey m d z * star (twistKey k e z) = twistKey (m+k) (d+e) z := by
  have hp : plusKey (m+k) (d+e) = plusKey m d + plusKey k e := by
    rfl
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



end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp

variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}
open MagicAverage StabilizerRank

abbrev Ax (J : Type) := (J ⊕ J) × Fin 3
abbrev Data (J : Type) := E (Ax J)
def triple (z : Data J) (j : J ⊕ J) : Word 3 := fun a => z (j,a)
def tile (m : Mask J) : Data J := fun i => Sum.elim m.1 m.2 i.1
def tx (d : Msg J) : Labels (Ax J) :=
  ((fun i => px (Sum.elim d.1 d.2 i.1) i.2),(fun i => py (Sum.elim d.1 d.2 i.1) i.2))

lemma tile_add (m n : Mask J) : tile (m+n) = tile m + tile n := by
  funext i
  rcases i with ⟨i|i,a⟩ <;> rfl

lemma tx_add (d e : Msg J) : tx (d+e) = tx d + tx e := by
  ext i
  · rcases i with ⟨i|i,a⟩
    · exact congrFun (px_add (d.1 i) (e.1 i)) a
    · exact congrFun (px_add (d.2 i) (e.2 i)) a
  · rcases i with ⟨i|i,a⟩
    · exact congrFun (py_add (d.1 i) (e.1 i)) a
    · exact congrFun (py_add (d.2 i) (e.2 i)) a

lemma tx_zero : tx (0 : Msg J) = 0 := by
  rw [show (0 : Msg J) = 0 + 0 from (add_zero _).symm, tx_add, double_zero]

def tripMask (G : E H →ₗ[F] Mask J) : E H →ₗ[F] Data J where
  toFun a := tile (G a)
  map_add' a b := by rw [map_add,tile_add]
  map_smul' b a := by
    rcases two_cases b with rfl|rfl
    · simp only [zero_smul,map_zero,RingHom.id_apply]; ext ⟨i|i,a⟩ <;> rfl
    · simp

lemma tx_gate (m : Mask J) (d : Msg J) (z : Labels (Ax J)) :
    twistKey (tile m) (tx d) z =
      (∏ i, gate (d.1 i) (m.1 i) (triple z.1 (.inl i)) (triple z.2 (.inl i))) *
      (∏ i, gate (d.2 i) (m.2 i) (triple z.1 (.inr i)) (triple z.2 (.inr i))) := by
  have he (a : F) (t : Tag) (x y : Word 3) :
      signF (∑ j, px t j * x j) * signF (∑ j, (a*x j+py t j)*y j) = gate t a x y := by
    simp only [gate,dot_def,Finset.mul_sum,add_mul,mul_assoc,Finset.sum_add_distrib,
      sign_add]
    ring
  rw [twistKey,plusKey,dot_def,dot_def,Fintype.sum_prod_type,Fintype.sum_prod_type,
    ← sign_add,← Finset.sum_add_distrib,sign_sum,Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;> rw [sign_add]
  · exact he (m.1 i) (d.1 i) _ _
  · exact he (m.2 i) (d.2 i) _ _


def ar (x : E (Slots J K)) (i : J) : Word 7 := rawPart (row x i)
def first (x : E (Slots J K)) (i : J) : Word 8 := fun j => row x i (.inr (.inl j))
def second (x : E (Slots J K)) (i : J) : Word 8 := fun j => row x i (.inr (.inr j))

def character (e : E (Slots J K)) (m : Mask J) : ℂ :=
  (∏ i, headR (ar e i) (m.1 i)) * ∏ i, headF (first e i) (second e i) (m.2 i)

lemma character_norm (e : E (Slots J K)) (m : Mask J) :
    ‖character e m‖^2 = if pass e then 1 else 0 := by
  have hr (i : J) : ‖headR (ar e i) (m.1 i)‖ = 1 := by simp [headR,norm_mul,norm_ω]
  have hf (i : J) : ‖headF (first e i) (second e i) (m.2 i)‖ =
      if parity (pairPart (row e i)) = 0 then 1 else 0 := by
    rw [headF]
    change ‖if parity (pairPart (row e i)) = 0 then _ else (0:ℂ)‖ = _
    split_ifs <;> simp
  simp only [character,norm_mul,norm_prod,hr,Finset.prod_const_one,one_mul,hf]
  by_cases he : pass e
  · simp [he,he _]
  rw [if_neg he]
  unfold pass at he
  push Not at he
  obtain ⟨i,hi⟩ := he
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
  norm_num

def result (G : E H →ₗ[F] Mask J) (e : E (Slots J K)) : Outcome H (Ax J) where
  tag := tx (packTag e)
  coeff := fun a => character e (G a)
  rate := if pass e then 1 else 0
  ncoeff := fun _ => character_norm _ _
  unit := by split <;> norm_num

lemma result_zero (G : E H →ₗ[F] Mask J) :
    (result G (0:E (Slots J K))).tag = 0 ∧ (result G (0:E (Slots J K))).rate = 1 := by
  have h : packTag (0:E (Slots J K)) = 0 := by
    rw [show (0:E (Slots J K)) = 0+0 from (add_zero _).symm,packTag_add,double_zero]
  have hz : pass (0:E (Slots J K)) := by
    intro i
    simp [pairPart,row,parity]
  simp [result,h,tx_zero,hz]

def phaseR (z : Labels (Ax J)) (i : J) : ℂ :=
  ω ^ weight (seven (triple z.1 (.inl i)) (triple z.2 (.inl i)))
def phaseF (z : Labels (Ax J)) (i : J) : ℂ :=
  signF (dotF (triple z.1 (.inr i)) (triple z.2 (.inr i)))

def common (z : Labels (Ax J)) := (∏ i, phaseR z i) * ∏ i, phaseF z i
lemma common_unit (z : Labels (Ax J)) : ‖common z‖ = 1 := by
  simp [common,phaseR,phaseF,norm_mul,norm_prod,norm_ω]

def arrange (K : Type) (m : Mask J) (z : Labels (Ax J)) (b : E J) : E (Slots J K) :=
  Sum.elim (fun x =>
    let i := x.1
    let u := triple z.1 (.inr i)
    let v := triple z.2 (.inr i)
    Sum.elim (rawBits (m.1 i) (triple z.1 (.inl i)) (triple z.2 (.inl i)))
      (Sum.elim (evenBits (m.2 i + b i) u v) (evenBits (b i) u v)) x.2)
    (fun _ => 0)

lemma arrange_add (K : Type) (m m' : Mask J) (z z' : Labels (Ax J)) (b b' : E J) :
    arrange K (m+m') (z+z') (b+b') = arrange K m z b + arrange K m' z' b' := by
  have ht (x y : Data J) (i : J ⊕ J) : triple (x+y) i = triple x i + triple y i := rfl
  funext j
  rcases j with ⟨i, a|a|a⟩|j <;>
    simp only [arrange,Pi.add_apply,Prod.fst_add,Prod.snd_add,Sum.elim_inr,Sum.elim_inl,ht,
      zero_add,rawBits_add]
  · rw [add_add_add_comm,evenBits_add,Pi.add_apply]
  · rw [evenBits_add,Pi.add_apply]

def read (G : E H →ₗ[F] Mask J) (p : Slots J K ≃ Fin n) :
    (Input H (Ax J) × E J) →ₗ[F] Word n where
  toFun z := arrange K (G z.1.1) z.1.2 z.2 ∘ p.symm
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,arrange_add]
    rfl
  map_smul' c x := by
    rcases two_cases c with rfl|rfl
    · have h : arrange K (0 : Mask J) 0 0 = 0 := by
        simpa only [zero_add,double_zero] using arrange_add K (0 : Mask J) 0 0 0 0 0
      simp [h]
    · simp


def letter (e x : F) : ℂ := signF (e*x) * ω ^ x.val

lemma sample_prod (e x : Word n) : (∏ i, letter (e i) (x i)) = sample e x := by
  rw [sample,weight,dot_def,sign_sum,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  rfl

lemma sample_line (e x : Word n) :
    signF (dotF e x) * T n (asBits n x) =
    (Real.sqrt 2 : ℂ)⁻¹ ^ n * (∏ i, letter (e i) (x i)) := by
  have he (a : F) : bitT (asBool a) = (Real.sqrt 2 : ℂ)⁻¹ * ω ^ a.val := by
    rcases two_cases a with rfl|rfl <;> simp [bitT,div_eq_mul_inv,mul_comm,show (1 : F).val = 1 by decide]
  simp only [T,asBits_apply,he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,letter,sign_sum,dot_def]
  ring

variable (G : E H →ₗ[F] Mask J) (p : Slots J K ≃ Fin n)

def channelR (e : E (Slots J K)) (m : Mask J) (z : Labels (Ax J)) (i : J) : ℂ :=
  sample (ar e i) (rawBits (m.1 i) (triple z.1 (.inl i)) (triple z.2 (.inl i)))
def channelF (e : E (Slots J K)) (m : Mask J) (z : Labels (Ax J)) (i : J) (t : F) : ℂ :=
  sample (first e i) (evenBits (m.2 i+t) (triple z.1 (.inr i)) (triple z.2 (.inr i))) *
  sample (second e i) (evenBits t (triple z.1 (.inr i)) (triple z.2 (.inr i)))

lemma letters (e : E (Slots J K)) (m : Mask J) (z : Labels (Ax J)) (b : E J) :
    (∏ j, letter (e j) (arrange K m z b j)) =
    (∏ i, channelR e m z i) * ∏ i, channelF e m z i (b i) := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type,← Finset.prod_mul_distrib]
  have hz (k : K) : letter (e (.inr k)) (arrange K m z b (.inr k)) = 1 := by
    simp [arrange,letter]
  simp only [hz,Finset.prod_const_one,mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,channelR,channelF,← sample_prod,
    ← sample_prod,← sample_prod]
  rfl


lemma letters_sum (e : E (Slots J K)) (m : Mask J) (z : Labels (Ax J)) :
    (∑ b : E J, ∏ j, letter (e j) (arrange K m z b j)) =
    2 ^ Fintype.card J * (character e m * common z * twistKey (tile m) (tx (packTag e)) z) := by
  simp_rw [letters]
  rw [← Finset.mul_sum,← Fintype.prod_sum (channelF e m z),tx_gate]
  have h (i : J) : (∑ b, channelF e m z i b) =
      2 * headF (first e i) (second e i) (m.2 i) * phaseF z i *
        gate ((packTag e).2 i) (m.2 i) (triple z.1 (.inr i)) (triple z.2 (.inr i)) :=
    sampleF (first e i) (second e i) _ _ _
  simp_rw [h]
  have h' (i : J) : channelR e m z i = headR (ar e i) (m.1 i) * phaseR z i *
        gate ((packTag e).1 i) (m.1 i) (triple z.1 (.inl i)) (triple z.2 (.inl i)) :=
    sampleR (ar e i) _ _ _
  simp only [h',character,common,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  ring

def measured (e : Word n) : Outcome H (Ax J) := result G (e ∘ p)
def amplify (J : Type) [Fintype J] (n : ℕ) : ℂ := (Real.sqrt 2 : ℂ)⁻¹ ^ n * 2 ^ Fintype.card J

lemma read_sum (e : Word n) (z : Input H (Ax J)) :
    (∑ t, signF (dotF e (read G p (z,t))) * T n (asBits n (read G p (z,t)))) =
    amplify J n * (measured G p e).signal (tripMask G) common z := by
  have h (t : E J) (j : Slots J K) :
      read G p (z,t) (p j) = arrange K (G z.1) z.2 t j := by simp [read]
  simp_rw [sample_line,← Equiv.prod_comp p,h]
  have he := letters_sum (e ∘ p) (G z.1) z.2
  simp only [Function.comp_apply] at he
  rw [← Finset.mul_sum,he,amplify,← mul_assoc]
  rfl


lemma read_gather (v : QState n) (b : Word n) (z : Input H (Ax J)) :
    gather (read G p) (twisted v b) z =
      amplify J n * mixSignal (tripMask G) common (measured G p) (ampT v) b z := by
  unfold gather mixSignal
  simp_rw [twist_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum,read_sum,mul_left_comm]

lemma filter_price (v : QState n) (c : ℂ) (b : Word n) :
    Admitted (c • mixSignal (tripMask G) common (measured G p) (ampT v) b) (stabRank v) := by
  have hn : amplify J n ≠ 0 := by
    have : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero this)) (pow_ne_zero _ (by norm_num))
  have he : c • mixSignal (tripMask G) common (measured G p) (ampT v) b =
      (fun z => c * (amplify J n)⁻¹ * gather (read G p) (twisted v b) z) := by
    funext z
    rw [Pi.smul_apply,smul_eq_mul,read_gather,mul_assoc,inv_mul_cancel_left₀ hn]
  rw [he]
  intro a d ht
  exact admit_gather (twisted v b) (read G p) (c*(amplify J n)⁻¹) _ (rank_twist v b) ht

end Sharp
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp

open OAI.NumberTheory.Transcendence.Tensor
variable {U V X Y D : Type} [Fintype U] [Fintype V] [Fintype X] [Fintype Y] [Fintype D]

abbrev Panel (X Y : Type) := (X × Y) × (X × Y)
def toll (r s : Corners) (X Y : Type) [Fintype X] [Fintype Y] : ℝ :=
  dist r.a s.a * bits X + dist r.b s.b * bits Y +
  (dist r.d s.d * bits X + dist r.e s.e * bits Y)

lemma copy_grid (r s : Corners) (X Y : Type) [Fintype X] [Fintype Y] :
    GridPrice ((r.layout X Y).prod (s.layout X Y)) (wire (Panel X Y) ℂ)
      (toll r s X Y) := by
  let f := fun z : Panel X Y × Panel X Y =>
    (((z.1.1.1,z.2.1.1),(z.1.1.2,z.2.1.2)),((z.1.2.1,z.2.2.1),(z.1.2.2,z.2.2.2)))
  have hp := ((grid_wire r.a s.a X).tmul (grid_wire r.b s.b Y)).tmul
    ((grid_wire r.d s.d X).tmul (grid_wire r.e s.e Y))
  refine (hp.pull (f:=f) ?_).congr ?_
  · intro a x y h
    exact ⟨⟨⟨h.1.1.1,h.2.1.1⟩,⟨h.1.1.2,h.2.1.2⟩⟩,
      ⟨⟨h.1.2.1,h.2.2.1⟩,⟨h.1.2.2,h.2.2.2⟩⟩⟩
  · rintro ⟨⟨⟨x,y⟩,u,v⟩,⟨a,b⟩,c,d⟩
    simp only [f,tmul,wire,Prod.mk.injEq]
    split_ifs <;> simp_all

lemma move_grid (r s : Corners) {p : ℝ} {T : Panel X Y → ℂ}
    (hp : GridPrice (s.layout X Y) T p) :
    GridPrice (r.layout X Y) T (toll r s X Y + p) := by
  let f := fun z : Panel X Y × Panel X Y => (z,z.2)
  have hf : ((r.layout X Y).prod (s.layout X Y)).Local
      (((r.layout X Y).prod (s.layout X Y)).prod (s.layout X Y)) f := by
    intro a x y h
    exact ⟨h,h.2⟩
  have h := ((copy_grid r s X Y).tmul hp).resAny
    (Layout.res_pull_contract _ hf (((r.layout X Y).prod (s.layout X Y)).pure_const (1:ℂ)))
  exact h.congr (by intro x; simp [wire,f,tmul])

lemma star_face (a b c t : Plane) (X D : Type) [Fintype X] [Fintype D] (T : (X × X) × D → ℂ) :
    GridPrice (face a b c X X D) T
      (dist a t * bits X + dist b t * bits X + dist c t * bits D) := by
  let f := fun z : ((X × X) × D) × ((X × X) × D) =>
    (((z.1.1.1,z.2.1.1),(z.1.1.2,z.2.1.2)),(z.1.2,z.2.2))
  let L := (face a b c X X D).prod (Layout.atom t ((X × X) × D))
  have hf : L.Local (((Layout.wire a t X).prod (Layout.wire b t X)).prod
      (Layout.wire c t D)) f := by
    intro s x y h
    exact ⟨⟨⟨h.1.1.1,fun e => congrArg (fun z => z.1.1) (h.2 e)⟩,
      ⟨h.1.1.2,fun e => congrArg (fun z => z.1.2) (h.2 e)⟩⟩,
      ⟨h.1.2, fun e => congrArg (fun z : ((X × X) × D) => z.2) (h.2 e)⟩⟩
  have hg : L.At t (fun z => T z.2) := fun _ _ h => congrArg T (h.2 rfl)
  have hp := ((grid_wire a t X).tmul (grid_wire b t X)).tmul (grid_wire c t D)
  refine (hp.resAny (Layout.res_pull_contract _ hf hg.pure)).congr ?_
  rintro ⟨⟨x,y⟩,d⟩
  simp [wire,f,tmul,Fintype.sum_prod_type,mul_ite,ite_mul]


end Sharp
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp

variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}
open scoped ComplexConjugate
section Remove
variable (G : E H →ₗ[F] E I) (u : Word n → Outcome H I) (α : Word n → ℂ)
    (b : ErrorPair n) (s : E H → ErrorPair n → Prop)

def correction (w : E H) (z : Square H I) :=
  if w = 0 then 0 else
    ∑ e, if s w e then char e b * blockTerm G u α e w z else 0

def noise (e : ErrorPair n) (w : E H) (z : Square H I) : ℂ :=
  if (if w = 0 then e ≠ 0 else ¬ s w e) then blockTerm G u α e w z else 0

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
      by_cases h : s w e
      · rw [if_pos h,if_neg (not_not.mpr h),sub_self,mul_zero]
      · rw [if_neg h,if_pos h,sub_zero]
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


def discount (α : Word n → ℂ) (e : ErrorPair n) :=
  ‖α e.1‖^2 * ‖α e.2‖^2 - if e = 0 then 1 else 0


def pairProb (α : Word n → ℂ) (e : ErrorPair n) : ℝ := ‖α e.1‖^2 * ‖α e.2‖^2

lemma pairProb_sum : ∑ e, pairProb α e = (∑ i, ‖α i‖^2)^2 := by
  rw [Fintype.sum_prod_type]
  simp [pairProb,sq,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

def loss (ok : ErrorPair n → Prop) (e : ErrorPair n) (w : E H) : ℝ :=
  if w = 0 then 0 else if ok e ∧ ¬s w e then 1 else 0

lemma mass_per_pair (hα : α 0 = 1) (ok : ErrorPair n → Prop)
    (hok : ∀ e : ErrorPair n, ¬ok e → (u e.1).rate * (u e.2).rate = 0)
    (e : ErrorPair n) :
    (∑ w, ∑ z, ‖noise G u α s e w z‖^2) ≤
      (discount α e + pairProb α e * ∑ w, loss s ok e w) * Fintype.card (Side H I) := by
  have hn : 0 ≤ pairProb α e := by unfold pairProb; positivity
  have hl : (u e.1).rate * (u e.2).rate ≤ 1 :=
    (mul_le_mul (u e.1).unit (u e.2).unit (u e.2).nonneg (by norm_num)).trans (by norm_num)
  have hb := mul_le_of_le_one_right hn hl
  have hx (w : E H) :
      (∑ z, ‖blockTerm G u α e w z‖^2) =
      pairProb α e * ((u e.1).rate * (u e.2).rate) * Fintype.card (Side H I) := by
    simp only [blockTerm,weightPair,norm_mul,norm_star,mul_pow,← Finset.mul_sum,
      Outcome.walk_mass,pairProb,mul_assoc]
  have h (w : E H) : (∑ z, ‖noise G u α s e w z‖^2) ≤
      ((if w = 0 then discount α e else 0) + pairProb α e * loss s ok e w) *
        Fintype.card (Side H I) := by
    by_cases hw : w = 0
    · by_cases he : e = 0
      · simp [he,hw,noise,discount,hα,loss]
      simp only [noise,loss,hw,if_true,he,ne_eq,not_false_eq_true,hx,discount,if_false,
        sub_zero,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    by_cases ht : s w e
    · simp [noise,hw,ht,loss]
    simp only [noise,loss,hw,ht,if_false,not_false_eq_true,if_true,and_true,zero_add,hx]
    by_cases ha : ok e
    · rw [if_pos ha,mul_one]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    simp [ha,hok e ha]
  refine (Finset.sum_le_sum fun w _ => h w).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp


lemma choose_signs (hα : α 0 = 1) (hm : ∑ e, ‖α e‖^2 ≤ 17/16)
    (ok : ErrorPair n → Prop)
    (hok : ∀ e : ErrorPair n, ¬ok e → (u e.1).rate * (u e.2).rate = 0)
    (ht : (∑ e, pairProb α e * ∑ w, loss s ok e w) ≤ 1/16) :
    ∃ b : ErrorPair n,
      4 * (∑ z, ‖∑ e, char e b * ∑ w, noise G u α s e w z‖^2) <
        Fintype.card (Side H I) := by
  have hs : ∑ e, discount α e = (∑ e, ‖α e‖^2)^2 - 1 := by
    rw [← pairProb_sum]
    simp [discount,pairProb,Finset.sum_sub_distrib]
  have hh := (mean_noise G u α s).trans_le (Finset.sum_le_sum fun e _ =>
    mass_per_pair G u α s hα ok hok e)
  rw [← Finset.sum_mul, Finset.sum_add_distrib,hs] at hh
  obtain ⟨b,_,hb⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hh
  obtain ⟨c,_,hc⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hb
  refine ⟨(b,c), ?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4))
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left (by positivity) (by linarith [pow_le_pow_left₀ (by positivity) hm 2])

def Close (f g : Input H I → ℂ) (T : Square H I → ℂ) : Prop :=
  4 * (∑ z, ‖packet ((Fintype.card (E I) : ℂ)⁻¹ • f) g z - T z -
    Corners.identity _ _ z‖^2) < Fintype.card (Side H I)

lemma approximate (φ : Labels I → ℂ) (hφ : ∀ z, ‖φ z‖ = 1)
    (hα : α 0 = 1) (ht : (u 0).tag = 0) (hr : (u 0).rate = 1)
    (hm : ∑ e, ‖α e‖^2 ≤ 17/16)
    (ok : ErrorPair n → Prop)
    (hok : ∀ e : ErrorPair n, ¬ok e → (u e.1).rate * (u e.2).rate = 0)
    (htail : (∑ e, pairProb α e * ∑ w, loss s ok e w) ≤ 1/16) :
    ∃ b : ErrorPair n,
      4 * (∑ z, ‖packet ((Fintype.card (E I) : ℂ)⁻¹ • mixSignal G φ u α b.1)
          (mixSignal G φ u α b.2) z - (∑ w, correction G u α b s w z) -
          Corners.identity _ _ z‖^2) < Fintype.card (Side H I) := by
  obtain ⟨b,hb⟩ := choose_signs G u α s hα hm ok hok htail
  refine ⟨b,?_⟩
  simp_rw [residual G u α b s φ hφ hα ht hr]
  exact hb

end Remove

def count (z : E J) := Fintype.card {i // z i = 1}
def clipped (p : Slots J K ≃ Fin n) (e : ErrorPair n) := (e.1 + e.2) ∘ p
def listed (G : E H →ₗ[F] Mask J) (p : Slots J K ≃ Fin n)
    (L : Mask J → Finset (Msg J)) (w : E H) (e : ErrorPair n) : Prop :=
  visible (G w) (packTag (clipped p e)) ∈ L (G w)

structure Certificate (H J K : Type) [Fintype H] [Fintype J] [Fintype K]
    {n : ℕ} (α : Word n → ℂ) where
  G : E H →ₗ[F] Mask J
  p : Slots J K ≃ Fin n
  L : Mask J → Finset (Msg J)
  P : ℕ → ℕ → ℝ
  pos : ∀ i j, 0 < P i j
  cheap : ∀ m : Mask J, (L m).Nonempty →
    -(13/11 : ℝ) * (count m.1 + (count m.2 : ℝ)) + (2/5)*Real.logb 2 (L m).card ≤
      1 + Real.logb 2 (P (count m.1) (count m.2))
  avg : (∑ w, if w = 0 then 0 else P (count (G w).1) (count (G w).2)) ≤
    4 * 2^Fintype.card H * (652/1000 : ℝ)^Fintype.card J
  tail : (∑ e, pairProb α e * ∑ w,
      loss (listed G p L) (fun x => pass (clipped p x)) e w) ≤ 1/16


lemma certificates (H J K : Type) [Fintype H] [Fintype J] [Fintype K]
    (hn : Fintype.card (Slots J K) = n)
    (α : Word n → ℂ) (hm : ∑ e, ‖α e‖^2 ≤ 17/16)
    (ha : 4 * 2^Fintype.card H * (n+1:ℝ) * (765/1000)^Fintype.card J ≤ 1/16) :
    Nonempty (Certificate H J K α) := by
  have hv (e : ErrorPair n) : 0 ≤ pairProb α e := by unfold pairProb; positivity
  have hs : (∑ e, pairProb α e) ≤ 2 := by
    rw [pairProb_sum]
    linarith [pow_le_pow_left₀ (by positivity) hm 2]
  obtain ⟨G,p,L,P,hp,hc,hb,he⟩ :=
    weighted_exchange_cover H J K n hn (pairProb α) hv hs
  refine ⟨G,p,L,P,hp,hc,hb,?_⟩
  apply le_trans _ (he.trans ha)
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hv e)
  refine Finset.sum_le_sum fun w _ => le_of_eq ?_
  by_cases hw : w = 0
  · simp only [hw,loss,if_true]
  simp only [hw,if_false,loss,listed,clipped]
  congr 1

namespace Certificate
variable {α : Word n → ℂ} (t : Certificate H J K α)

def fixTerm (b : ErrorPair n) (w : E H) : Square H (Ax J) → ℂ :=
  correction (tripMask t.G) (measured t.G t.p) α b (listed t.G t.p t.L) w

def image (b : Word n) := mixSignal (tripMask t.G) common (measured t.G t.p) α b

lemma near (hα : α 0 = 1) (hm : ∑ e, ‖α e‖^2 ≤ 17/16) :
    ∃ b : ErrorPair n,
      Close (t.image b.1) (t.image b.2) (fun z => ∑ w, t.fixTerm b w z) := by
  have hok (e : ErrorPair n) (h : ¬ pass (clipped t.p e)) :
      (measured t.G t.p e.1).rate * (measured t.G t.p e.2).rate = 0 := by
    simp only [measured,result]
    split_ifs with hi hj <;> try simp only [mul_zero, zero_mul]
    exact (h (pass_add hi hj)).elim
  have hz := result_zero (K:=K) t.G
  exact approximate (tripMask t.G) (measured t.G t.p) α (listed t.G t.p t.L) common
    common_unit hα hz.1 hz.2 hm (fun e => pass (clipped t.p e)) hok t.tail
end Certificate

end Sharp
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp

open OAI.NumberTheory.Transcendence.Tensor
variable {U V X Y D : Type} [Fintype U] [Fintype V] [Fintype X] [Fintype Y] [Fintype D]

def hub : Corners := ⟨0,0,0,0⟩
def exchange (r : Corners) (p q : Plane) (X Y U D : Type)
    [Fintype X] [Fintype Y] [Fintype U] [Fintype D] : ℝ :=
  (dist r.a p * bits U + dist r.e p * bits U + dist (0:Plane) p * bits D) +
  (dist r.b q * bits U + dist r.d q * bits U + dist (0:Plane) q * bits D) +
  toll r hub X Y

variable {Z : Type} [Fintype Z]

def innerMap (f : V → X) (g : Z → Y) (z : Panel V Z) : Panel X Y :=
  ((f z.1.1,g z.1.2),(f z.2.1,g z.2.2))

lemma exchange_grid (r : Corners) (p q : Plane) (a : V → U) (b : Z → U)
    (f : V → X) (g : Z → Y) (A B : (U × U) × D → ℂ) (C : D → Panel X Y → ℂ) :
    GridPrice (r.layout V Z)
      (fun z => ∑ d, A ((a z.1.1,b z.2.2),d) * B ((b z.1.2,a z.2.1),d) *
        C d (innerMap f g z))
      (exchange r p q X Y U D) := by
  let L := (r.layout V Z).prod ((Layout.atom (0:Plane) D).prod (hub.layout X Y))
  let F := fun z : Panel V Z × D × Panel X Y =>
    ((((a z.1.1.1,b z.1.2.2),z.2.1),((b z.1.1.2,a z.1.2.1),z.2.1)),
      (innerMap f g z.1,z.2.2))
  have hf : L.Local (((face r.a r.e 0 U U D).prod (face r.b r.d 0 U U D)).prod
      ((r.layout X Y).prod (hub.layout X Y))) F := by
    intro s x y h
    exact ⟨⟨⟨⟨fun e => congrArg a (h.1.1.1 e),fun e => congrArg b (h.1.2.2 e)⟩,h.2.1⟩,
      ⟨⟨fun e => congrArg b (h.1.1.2 e),fun e => congrArg a (h.1.2.1 e)⟩,h.2.1⟩⟩,
      ⟨⟨⟨fun e => congrArg f (h.1.1.1 e),fun e => congrArg g (h.1.1.2 e)⟩,
      ⟨fun e => congrArg f (h.1.2.1 e),fun e => congrArg g (h.1.2.2 e)⟩⟩,h.2.2⟩⟩
  have hg : L.At 0 (fun z => C z.2.1 z.2.2) := by
    intro x y h
    have e : x.2.2 = y.2.2 := Prod.ext (Prod.ext (h.2.2.1.1 rfl) (h.2.2.1.2 rfl))
      (Prod.ext (h.2.2.2.1 rfl) (h.2.2.2.2 rfl))
    exact congrArg₂ C (h.2.1 rfl) e
  have hp := ((star_face r.a r.e 0 p U D A).tmul (star_face r.b r.d 0 q U D B)).tmul
    (copy_grid r hub X Y)
  refine (hp.resAny (Layout.res_pull_contract _ hf hg.pure)).congr ?_
  intro z
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [F,tmul,wire,ite_mul,mul_ite]

variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}

abbrev Live (m : E I) := {i // m i = 1}
abbrev Idle (m : E I) := {i // ¬ m i = 1}
def live (m x : E I) : E (Live m) := fun i => x i
def idle (m x : E I) : E (Idle m) := fun i => x i

lemma count_eq (m : E I) : count m = ∑ i, if m i = 1 then 1 else 0 := by
  rw [count,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]

lemma count_tile (m : Mask J) : count (tile m) = 3 * (count m.1 + count m.2) := by
  let e : Live (tile m) ≃ (Live m.1 ⊕ Live m.2) × Fin 3 := {
    toFun := fun x => match x with
      | ⟨(.inl i,a),h⟩ => (.inl ⟨i,h⟩,a)
      | ⟨(.inr i,a),h⟩ => (.inr ⟨i,h⟩,a)
    invFun := fun x => match x with
      | (.inl ⟨i,h⟩,a) => ⟨(.inl i,a),h⟩
      | (.inr ⟨i,h⟩,a) => ⟨(.inr i,a),h⟩
    left_inv := by rintro ⟨⟨i|i,a⟩,h⟩ <;> rfl
    right_inv := by rintro ⟨⟨i,h⟩|⟨i,h⟩,a⟩ <;> rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_comm] at h
  exact h

lemma count_idle (m : E I) :
    (Fintype.card (Idle m) : ℝ) = (Fintype.card I : ℝ) - count m := by
  rw [Fintype.card_subtype_compl,Nat.cast_sub (Fintype.card_subtype_le _),count]

lemma live_tx (m : Mask J) (x : Msg J) :
    live (tile m) (tx (visible m x)).1 = live (tile m) (tx x).1 ∧
    live (tile m) (tx (visible m x)).2 = live (tile m) (tx x).2 := by
  constructor <;> funext i <;> rcases i with ⟨⟨j|j,a⟩,h⟩ <;>
    simp only [tile,Sum.elim_inl,Sum.elim_inr] at h <;>
    simp only [live,tx,visible,Sum.elim_inl,Sum.elim_inr,screen,h,if_true]

lemma live_dot (m x y : E I) : dotF x y =
    dotF (live m x) (live m y) + dotF (idle m x) (idle m y) := by
  exact (Fintype.sum_subtype_add_sum_subtype (fun i => m i = 1) fun i => x i*y i).symm

lemma live_eq (m x y u q : E I) :
    (x+q = mux m u y) ↔
      (live m x + live m q = live m y ∧ idle m x + idle m q = idle m u) := by
  have h (i : Idle m) : m i = 0 := (two_cases (m i)).resolve_right i.2
  constructor
  · intro he
    constructor
    · funext i
      simpa [live,mux,i.2] using congrFun he i
    · funext i
      simpa [idle,mux,h i] using congrFun he i
  · rintro ⟨hx,hy⟩
    funext i
    rcases two_cases (m i) with hi|hi
    · simpa [idle,mux,hi] using congrFun hy (⟨i,by simp [hi]⟩ : Idle m)
    · simpa [live,mux,hi] using congrFun hx (⟨i,hi⟩ : Live m)


def checkEq (x y : X) : ℂ := if x = y then 1 else 0

def flip (m : E I) (d : Labels I) (x v : E (Live m)) :=
  checkEq (x+live m d.2) v * signF (dotF (live m d.1) x)

def pause (m : E I) (w : E H) (d : Labels I) (z : Square H (Idle m)) :=
  checkEq (z.1.1.1+w) z.2.1.1 *
  checkEq (z.1.1.2+idle m d.2) z.2.1.2 *
  checkEq (z.1.2+idle m d.2) z.2.2 *
  signF (dotF (idle m d.1) z.1.1.2) * signF (dotF (idle m d.1) z.1.2)

def rest (m : E I) (v : E H × E I) := (v.1,idle m v.2)

lemma path_parts (m : E I) (w : E H) (d : Labels I) (z : Square H I) :
    path m w d z =
      flip m d (live m z.1.1.2) (live m z.2.2) *
      flip m d (live m z.1.2) (live m z.2.1.2) *
      pause m w d (innerMap (rest m) (idle m) z) := by
  have eq (x y u q : E I) :
      (if x+q = mux m u y then (1:ℂ) else 0) =
      checkEq (live m x + live m q) (live m y) * checkEq (idle m x + idle m q) (idle m u) := by
    simp only [live_eq]
    unfold checkEq
    split_ifs <;> simp_all
  simp only [path,channel,eq,flip,pause,rest,innerMap,live_dot m d.1,sign_add]
  unfold checkEq
  ring

lemma flip_visible (m : Mask J) (d : Msg J) :
    flip (tile m) (tx (visible m d)) = flip (tile m) (tx d) := by
  funext x v
  unfold flip
  rw [(live_tx m d).1,(live_tx m d).2]


def cost (r : Corners) (p q : Plane) (H : Type) [Fintype H]
    (m : Mask J) (L : Finset (Msg J)) :=
  exchange r p q (E H × E (Idle (tile m))) (E (Idle (tile m))) (E (Live (tile m))) L

lemma combine_grid (r : Corners) (p q : Plane) (m : Mask J) (w : E H)
    (L : Finset (Msg J)) (d : K → Msg J) (c : K → E H → E H → ℂ) :
    GridPrice (r.layout (E H × Data J) (Data J))
      (fun z => ∑ i, if visible m (d i) ∈ L then
        c i z.1.1.1 z.2.1.1 * path (tile m) w (tx (d i)) z else 0)
      (cost r p q H m L) := by
  let M := tile m
  let A := fun z : (E (Live M) × E (Live M)) × L => flip M (tx z.2) z.1.1 z.1.2
  let C := fun (j : L) (z : Square H (Idle M)) =>
    ∑ i, if visible m (d i) = j.val then
      c i z.1.1.1 z.2.1.1 * pause M w (tx (d i)) z else 0
  have hp := exchange_grid r p q (fun v : E H × Data J => live M v.2)
    (live M) (rest M) (idle M) A A C
  refine hp.congr ?_
  intro z
  unfold C
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : visible m (d i) ∈ L
  · let j : L := ⟨visible m (d i),hi⟩
    rw [Finset.sum_eq_single j,if_pos hi,if_pos (show visible m (d i) = j.val from rfl),path_parts]
    · have he : flip M (tx j.val) = flip M (tx (d i)) := flip_visible m (d i)
      simp only [A,he,innerMap,rest,M]
      ring
    · intro k _ h
      rw [if_neg (show visible m (d i) ≠ k.val from fun e => h (Subtype.ext e.symm)),mul_zero]
    · simp
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg (show visible m (d i) ≠ k.val from fun e => hi (e.symm ▸ k.property)),mul_zero]


namespace Certificate
variable {α : Word n → ℂ} (t : Certificate H J K α)

lemma fix_grid (r : Corners) (p q : Plane) (b : ErrorPair n) (w : E H) :
    GridPrice (r.layout (E H × Data J) (Data J)) (t.fixTerm b w)
      (cost r p q H (t.G w) (t.L (t.G w))) := by
  by_cases hw : w = 0
  · rw [show t.fixTerm b w = 0 by ext z; simp [fixTerm,correction,hw]]
    exact GridPrice.zero ..
  let u := measured t.G t.p
  let d := fun e : ErrorPair n => packTag (clipped t.p e)
  let c := fun (e : ErrorPair n) (x y : E H) =>
    char e b * (weightPair α e * ((u e.1).coeff x * star ((u e.2).coeff y)))
  refine (combine_grid r p q (t.G w) w (t.L (t.G w)) d c).congr ?_
  intro z
  rw [fixTerm,correction,if_neg hw]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : visible (t.G w) (d e) ∈ t.L (t.G w)
  · rw [if_pos he,if_pos (show listed t.G t.p t.L w e from he)]
    have h : tx (d e) = (u e.1).tag + (u e.2).tag := by
      change tx (packTag ((e.1 ∘ t.p)+(e.2 ∘ t.p))) = _
      rw [packTag_add,tx_add]
      rfl
    rw [h]
    simp only [blockTerm,Outcome.walk,plusKey,c,mul_assoc]
    rfl
  · rw [if_neg he,if_neg (show ¬ listed t.G t.p t.L w e from he)]

lemma empty_fix (b : ErrorPair n) (w : E H) (h : t.L (t.G w) = ∅) : t.fixTerm b w = 0 := by
  ext z
  simp [fixTerm,correction,listed,h]

end Certificate

end Sharp
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp
variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}
open OAI.NumberTheory.Transcendence.Tensor

def outer : Corners where
  a := !₂[(28:ℝ)/53,45/53]
  b := !₂[(-28:ℝ)/53,45/53]
  d := !₂[(-28:ℝ)/53,-45/53]
  e := !₂[(28:ℝ)/53,-45/53]

def inside : Corners where
  a := !₂[(1:ℝ)/1000,1/1000]
  b := !₂[(-1:ℝ)/1000,1/1000]
  d := !₂[(-1:ℝ)/1000,-1/1000]
  e := !₂[(1:ℝ)/1000,-1/1000]

def east : Plane := !₂[(8:ℝ)/10000,0]
def west : Plane := !₂[(-8:ℝ)/10000,0]

lemma outer_metric :
    dist outer.a 0 = 1 ∧ dist outer.b 0 = 1 ∧ dist outer.d 0 = 1 ∧ dist outer.e 0 = 1 ∧
    dist outer.a outer.b = 56/53 ∧ dist outer.d outer.e = 56/53 ∧
    dist outer.a outer.d = 2 ∧ dist outer.b outer.e = 2 ∧
    dist outer.b outer.d = 90/53 ∧ dist outer.a outer.e = 90/53 := by
  norm_num [outer, EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ,
    Real.dist_eq, Real.sqrt_eq_iff_eq_sq]

lemma outer_width : outer.width = 146/53 := by
  obtain ⟨_,_,_,_,ab,de,_,_,bd,ae⟩ := outer_metric
  rw [Corners.width, ab, bd, de, dist_comm outer.e, ae]
  norm_num

lemma inside_width : inside.width = 1/250 := by
  have h : dist inside.a inside.b = 1/500 ∧ dist inside.b inside.d = 1/500 ∧
      dist inside.d inside.e = 1/500 ∧ dist inside.e inside.a = 1/500 := by
    norm_num [inside, EuclideanSpace.dist_eq, Fin.sum_univ_succ, Real.dist_eq, Real.sqrt_eq_iff_eq_sq]
  rw [Corners.width,h.1,h.2.1,h.2.2.1,h.2.2.2]
  norm_num

def radial : ℝ := 141422/100000000
def rib : ℝ := 101981/100000000
def liftCost : ℝ := 9986228/10000000

lemma inside_metric :
    dist inside.a 0 ≤ radial ∧ dist inside.b 0 ≤ radial ∧
    dist inside.d 0 ≤ radial ∧ dist inside.e 0 ≤ radial ∧
    dist inside.a east ≤ rib ∧ dist inside.e east ≤ rib ∧
    dist inside.b west ≤ rib ∧ dist inside.d west ≤ rib ∧
    dist (0:Plane) east = 8/10000 ∧ dist (0:Plane) west = 8/10000 := by
  norm_num [inside,east,west,radial,rib,EuclideanSpace.dist_eq,EuclideanSpace.norm_eq,
    Fin.sum_univ_succ,Real.dist_eq, Real.sqrt_eq_iff_eq_sq,Real.sqrt_le_iff]
  repeat' apply And.intro
  all_goals
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    norm_num [inv_pow,div_pow,Real.sq_sqrt]

lemma lift_metric :
    dist outer.a inside.a ≤ liftCost ∧ dist outer.b inside.b ≤ liftCost ∧
    dist outer.d inside.d ≤ liftCost ∧ dist outer.e inside.e ≤ liftCost := by
  norm_num [outer,inside,liftCost,EuclideanSpace.dist_eq,Fin.sum_univ_succ,Real.dist_eq,
    Real.sqrt_le_iff]
  repeat' apply And.intro
  all_goals
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    norm_num [inv_pow,div_pow,Real.sq_sqrt]


lemma toll_le (r s : Corners) (X Y : Type) [Fintype X] [Fintype Y] (c : ℝ)
    (ha : dist r.a s.a ≤ c) (hb : dist r.b s.b ≤ c) (hd : dist r.d s.d ≤ c) (he : dist r.e s.e ≤ c) :
    toll r s X Y ≤ 2*c*(bits X + bits Y) := by
  unfold toll
  linarith [mul_le_mul_of_nonneg_right ha (bits_nonneg X),
    mul_le_mul_of_nonneg_right hd (bits_nonneg X),mul_le_mul_of_nonneg_right hb (bits_nonneg Y),
    mul_le_mul_of_nonneg_right he (bits_nonneg Y)]

lemma exchange_bound (X Y U D : Type) [Fintype X] [Fintype Y] [Fintype U] [Fintype D] :
    exchange inside east west X Y U D ≤
      2*radial*(bits X + bits Y) + 4*rib*bits U + (16/10000)*bits D := by
  obtain ⟨a,b,d,e,g,h,i,j,s,t⟩ := inside_metric
  unfold exchange
  rw [s,t]
  linarith [toll_le inside hub X Y radial a b d e,
    mul_le_mul_of_nonneg_right g (bits_nonneg U),mul_le_mul_of_nonneg_right h (bits_nonneg U),
    mul_le_mul_of_nonneg_right i (bits_nonneg U),mul_le_mul_of_nonneg_right j (bits_nonneg U)]

def volume (H I : Type) [Fintype H] [Fintype I] : ℝ := Fintype.card H + 2*(Fintype.card I : ℝ)
def baseCost (H J : Type) [Fintype H] [Fintype J] : ℝ := 2*radial*volume H (Ax J)

lemma cost_le (H : Type) [Fintype H] (m : Mask J) (L : Finset (Msg J)) :
    cost inside east west H m L ≤
      baseCost H J + inside.width * (-(13/11) * (count m.1 + (count m.2:ℝ)) +
        (2/5)*Real.logb 2 L.card) := by
  unfold cost
  refine (exchange_bound _ _ _ _).trans ?_
  rw [bits_prod,bits_E,bits_E,bits_E,bits_eq,Fintype.card_coe,count_idle,
      show Fintype.card (Live (tile m)) = count (tile m) from rfl,
      count_tile,inside_width]
  unfold baseCost volume radial rib
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) (count m.1),Nat.cast_nonneg (α:=ℝ) (count m.2)]

lemma lift_le (H I : Type) [Fintype H] [Fintype I] :
    toll outer inside (E H × E I) (E I) ≤ 2*liftCost*volume H I := by
  obtain ⟨a,b,d,e⟩ := lift_metric
  refine (toll_le _ _ _ _ _ a b d e).trans ?_
  rw [bits_prod,bits_E,bits_E,volume]
  exact le_of_eq (by ring)


end Sharp
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp

open OAI.NumberTheory.Transcendence.Tensor
variable {U V X Y D : Type} [Fintype U] [Fintype V] [Fintype X] [Fintype Y] [Fintype D]
variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}

lemma grouped_price {M : Layout Plane X} {w b k : ℝ}
    (hw : Width M.supp w) (hw' : 0 ≤ w) (hk : 0 < k)
    (s : Finset U) (f : U → V) (g : V → ℝ) (hg : ∀ v, 0 < g v)
    (ht : ∑ i ∈ s, g (f i) ≤ k)
    (T : U → X → ℂ)
    (hT : ∀ i ∈ s, GridPrice M (T i) (b + w * (1 + Real.logb 2 (g (f i))))) :
    GridPrice M (fun z => ∑ i ∈ s, T i z) (b + w * (1 + Real.logb 2 k + bits V)) := by
  let W := fun v => s.filter fun i => f i = v
  have hp (v : V) : GridPrice M (fun z => ∑ i ∈ W v, T i z) (b + w * (1 + Real.logb 2 k)) := by
    by_cases he : (W v).Nonempty
    · have hm : 0 < ((W v).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr he)
      have hc : g v * (W v).card ≤ k := by
        calc
          _ = ∑ _i ∈ W v, g v := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
          _ = ∑ i ∈ W v, g (f i) := Finset.sum_congr rfl fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]
          _ ≤ ∑ i ∈ s, g (f i) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) (fun _ _ _ => (hg _).le)
          _ ≤ k := ht
      have hc' := (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (mul_pos (hg v) hm) hk).mpr hc
      rw [Real.logb_mul (hg v).ne' hm.ne'] at hc'
      have h (i : W v) : GridPrice M (T i.val) (b + w * (1 + Real.logb 2 (g v))) := by
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp i.property
        simpa only [h2] using hT _ h1
      refine ((GridPrice.sum hw h).mono ?_).congr ?_
      · rw [bits_eq,Fintype.card_coe]
        linarith [mul_le_mul_of_nonneg_left hc' hw']
      · intro z
        exact ((W v).sum_subtype (fun _ => Iff.rfl) (fun i => T i z)).symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp only [Finset.sum_empty]
      exact GridPrice.zero M (b + w * (1 + Real.logb 2 k))
  refine ((GridPrice.sum hw hp).mono (le_of_eq (by ring))).congr ?_
  exact fun z => Finset.sum_fiberwise s f (fun i => T i z)


abbrev ClassID (J : Type) [Fintype J] := Fin (Fintype.card J+1) × Fin (Fintype.card J+1)

def classID (m : Mask J) : ClassID J :=
  (⟨count m.1,Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩,
   ⟨count m.2,Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩)

def budget (H J : Type) [Fintype H] [Fintype J] : ℝ :=
  4 * 2^Fintype.card H * (652/1000 : ℝ)^Fintype.card J

namespace Certificate
variable {α : Word n → ℂ} (t : Certificate H J K α)

lemma all_grid (b : ErrorPair n) :
    GridPrice (inside.layout (E H × Data J) (Data J))
      (fun z => ∑ w, t.fixTerm b w z)
      (baseCost H J + inside.width * (1 + Real.logb 2 (budget H J) + bits (ClassID J))) := by
  let s : Finset (E H) := Finset.univ.filter (fun w => w ≠ 0)
  let g := fun i : ClassID J => t.P i.1 i.2
  let f := fun w => classID (t.G w)
  have ht : ∑ w ∈ s, g (f w) ≤ budget H J := by
    apply le_trans _ t.avg
    unfold s
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : w = 0 <;> simp only [hw,ne_eq,not_true_eq_false,not_false_eq_true,if_true,if_false]
    all_goals exact le_rfl
  have hw : 0 ≤ inside.width := by rw [inside_width]; norm_num
  have hp (w : E H) (_ : w ∈ s) : GridPrice (inside.layout (E H × Data J) (Data J))
      (t.fixTerm b w) (baseCost H J + inside.width * (1 + Real.logb 2 (g (f w)))) := by
    by_cases h : (t.L (t.G w)).Nonempty
    · exact (t.fix_grid inside east west b w).mono ((cost_le _ _ _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (t.cheap _ h) hw)))
    rw [t.empty_fix b w (Finset.not_nonempty_iff_eq_empty.mp h)]
    exact GridPrice.zero ..
  refine (grouped_price (inside.width_layout _ _) hw
    (show 0 < budget H J by unfold budget; positivity) s f g (fun _ => t.pos _ _) ht _ hp).congr ?_
  intro z
  unfold s
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : w = 0
  · simp [h,fixTerm,correction]
  · simp [h]
end Certificate

end Sharp
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp
variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}
open OAI.NumberTheory.Transcendence.Tensor Filter Topology

set_option exponentiation.threshold 1500 in
lemma rates :
    (2:ℝ)^234 * (765/1000:ℝ)^607 < 1 ∧ (2:ℝ)^374 * (652/1000:ℝ)^607 < 1 := by
  norm_num

lemma vanish {r : ℝ} (hp : 0 ≤ r) (hr : r < 1) (a b c : ℝ) :
    Tendsto (fun n : ℕ => (a*(n:ℝ)^2+b*n+c)*r^n) atTop (𝓝 0) := by
  have h := (((tendsto_pow_const_mul_const_pow_of_lt_one 2 hp hr).const_mul a).add
    ((tendsto_pow_const_mul_const_pow_of_lt_one 1 hp hr).const_mul b)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hp hr).const_mul c)
  simpa only [pow_one,mul_zero,add_zero,add_mul,mul_assoc] using h

def short (l : ℕ) :=
  4 * (2:ℝ)^(234*l) * ((13968*l:ℕ)+1:ℝ) * (765/1000)^ (607*l) ≤ 1/16

def save (l : ℕ) :=
  2 * (4 * (2:ℝ)^(234*l) * (652/1000)^(607*l)) * (607*l+1:ℝ)^2 * 2^(140*l) ≤ 1

lemma available : ∃ l₀ : ℕ, ∀ l ≥ l₀, 10000000 ≤ l ∧ short l ∧ save l := by
  have h := (vanish (by positivity) rates.1 0 (4*13968) 4).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))
  have k := (vanish (by positivity) rates.2 (8*607^2) (16*607) 8).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  rw [← eventually_atTop]
  filter_upwards [eventually_ge_atTop 10000000,h,k] with l hl h1 h2
  refine ⟨hl,le_trans (le_of_eq ?_) (le_of_lt h1),le_trans (le_of_eq ?_) (le_of_lt h2)⟩
  · push_cast
    rw [pow_mul,pow_mul,mul_pow]
    ring
  · rw [show 374 = 234+140 from rfl,pow_add,pow_mul,pow_mul,pow_mul,mul_pow,mul_pow]
    ring


lemma savings {l : ℕ} (H J : Type) [Fintype H] [Fintype J]
    (hh : Fintype.card H = 234*l) (hj : Fintype.card J = 607*l) (hs : save l) :
    1 + Real.logb 2 (budget H J) + bits (ClassID J) ≤ -140*(l:ℝ) := by
  have hp : 0 < budget H J := by unfold budget; positivity
  have hc : (Fintype.card (ClassID J) : ℝ) = (607*l + 1 : ℝ)^2 := by
    simp [ClassID,Fintype.card_prod,hj,sq]
  have hx : 0 < (Fintype.card (ClassID J) : ℝ) := by rw [hc]; positivity
  have he : 2 * budget H J * Fintype.card (ClassID J) * (2:ℝ)^(140*l) ≤ 1 := by
    rw [hc,budget,hh,hj]
    exact hs
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) he
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_mul (by positivity) hx.ne',
    Real.logb_mul (by positivity) hp.ne',Real.logb_pow] at h
  rw [bits_eq,hc]
  rw [hc] at h
  push_cast at h
  norm_num at h
  linarith

lemma volume_eq {l : ℕ} (H J : Type) [Fintype H] [Fintype J]
    (hh : Fintype.card H = 234*l) (hj : Fintype.card J = 607*l) :
    volume H (Ax J) = 7518*(l:ℝ) := by
  simp [volume,Ax,Fintype.card_sum,Fintype.card_prod,hh,hj]
  ring

lemma correction_bound {l : ℕ} {α : Word n → ℂ} (t : Certificate H J K α)
    (hh : Fintype.card H = 234*l) (hj : Fintype.card J = 607*l)
    (hl : 10000000 ≤ l) (hs : save l) (b : ErrorPair n) :
    GridPrice (outer.layout (E H × Data J) (Data J))
      (fun z => ∑ w, t.fixTerm b w z) (2*volume H (Ax J) - 10104) := by
  apply (move_grid outer inside (t.all_grid b)).mono
  refine (add_le_add (lift_le H (Ax J)) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (savings H J hh hj hs) (by rw [inside_width];norm_num)))).trans ?_
  rw [baseCost,inside_width,volume_eq H J hh hj,liftCost,radial]
  linarith [show (10000000:ℝ) ≤ l by exact_mod_cast hl]

end Sharp
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp
variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}
open OAI.NumberTheory.Transcendence.Tensor StabilizerRank MagicAverage

lemma lower_rank {r : ℕ} {f g : Input H I → ℂ}
    (hf : ∀ c : ℂ, Admitted (c • f) r) (hg : Admitted g r)
    {R : Square H I → ℂ}
    (hs : GridPrice (outer.layout (E H × E I) (E I)) R (2*volume H I - 10104))
    (he : Close f g R) :
    (25/81) * (Fintype.card H : ℝ) - 3400 < Real.logb 2 r := by
  obtain ⟨ha,hb,hd,he',ab,de,ad,be,_,_⟩ := outer_metric
  have hf' := hf (Fintype.card (E I) : ℂ)⁻¹ (a:=outer.a) (b:=outer.b)
    ⟨ha,hb,by rw [ab];norm_num,by norm_num,by norm_num⟩
  have hg' := hg (a:=outer.d) (b:=outer.e)
    ⟨hd,he',by rw [de];norm_num,by norm_num,by norm_num⟩
  have hp := grid_join outer 0 hf' hg'
  have h := outer.lower (hp.minus hs (outer.width_layout _ _))
    double_zero double_zero (by rw [outer_width]; norm_num) he
  rw [outer_width,bits_prod,bits_E,bits_E,ad,be,volume] at h
  rw [← sub_lt_iff_lt_add, lt_max_iff] at h
  rcases h with h|h <;> linarith

lemma large_rank {l : ℕ} (H J K : Type) [Fintype H] [Fintype J] [Fintype K]
    (hn : Fintype.card (Slots J K) = n) (hh : Fintype.card H = 234*l)
    (hj : Fintype.card J = 607*l) (hl : 10000000 ≤ l) (hs : save l)
    (ht : 4 * 2^Fintype.card H * (n+1:ℝ) * (765/1000)^Fintype.card J ≤ 1/16)
    (v : QState n) (hv : ∑ x, star (T n x) * v x = 1)
    (he : ∑ x, ‖v x - T n x‖^2 ≤ 1/16) :
    (25/81) * (Fintype.card H : ℝ) - 3400 < Real.logb 2 (stabRank v) := by
  have hα := (ampT_0 v).trans hv
  have hm := ampT_bound v hα he
  obtain ⟨t⟩ := certificates H J K hn (ampT v) hm ht
  obtain ⟨b,hb⟩ := t.near hα hm
  have hf : ∀ c, Admitted (c • t.image b.1) (stabRank v) :=
    fun c => filter_price t.G t.p v c b.1
  have hg : Admitted ((1:ℂ) • t.image b.2) (stabRank v) := filter_price t.G t.p v 1 b.2
  rw [one_smul] at hg
  exact lower_rank hf hg (correction_bound t hh hj hl hs b) hb


end Sharp
end ApproxStabilizerRank.PlaneProof
end

open scoped Classical BigOperators
open StabilizerRank ApproxStabilizerRank.PlaneProof.Sharp
theorem solution :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 13968 ∣ N →
    let T : QState N := fun x => ∏ j : Fin N,
        ((if x j then Complex.exp (Complex.I * (Real.pi : ℂ) / 4)
          else (1 : ℂ)) / (Real.sqrt 2 : ℂ))
    ∀ v : QState N, (∑ x, star (T x) * v x) = 1 →
      (∑ x, ‖v x - T x‖ ^ 2) ≤ (1 : ℝ) / 16 →
      (2 : ℝ) ^ ((N : ℝ) / 194) ≤ 2 * (stabRank v : ℝ) := by
  obtain ⟨l₀,h₀⟩ := available
  refine ⟨13968*l₀,?_⟩
  rintro N hN ⟨l,rfl⟩
  intro T v hv he
  obtain ⟨hl,ht,hs⟩ := h₀ l (by omega)
  have hn : Fintype.card (Slots (Fin (607*l)) (Fin (7*l))) = 13968*l := by
    simp [Slots,Bundle,Fintype.card_sum,Fintype.card_prod]
    omega
  have hb := large_rank (Fin (234*l)) (Fin (607*l)) (Fin (7*l)) hn (by simp) (by simp)
    hl hs (by rw [Fintype.card_fin,Fintype.card_fin]; exact ht) v hv he
  rw [Fintype.card_fin,Nat.cast_mul] at hb
  have hL : (10000000:ℝ) ≤ l := by exact_mod_cast hl
  have hp : (0:ℝ) < stabRank v := by
    by_contra! hz
    rw [le_antisymm hz (Nat.cast_nonneg _),Real.logb_zero] at hb
    linarith
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  rw [Real.logb_rpow (by norm_num) (by norm_num),Real.logb_mul (by positivity) hp.ne']
  push_cast
  norm_num
  linarith
