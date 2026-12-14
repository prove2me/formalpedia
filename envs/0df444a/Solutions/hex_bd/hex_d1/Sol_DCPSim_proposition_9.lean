-- Prove2me | solution 1 for DCPSim.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:20:18.475419+00:00
-- url     : https://prove2.me/submissions/8e59c77f-4d4b-4197-95eb-e23c38cedd9b

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

open DCPSim

namespace P2M_bdd1d8ee

variable {n : ℕ}

/-! ### Bits and scalars -/

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma add_self_bits (a : Bits n) : a + a = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (a i) with h | h <;> rw [h] <;> decide

lemma pow_mod_of_pow_eq_one {x : ℂ} {k : ℕ} (hx : x ^ k = 1) (m : ℕ) :
    x ^ (m % k) = x ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m k, pow_add, pow_mul, hx, one_pow, mul_one]

lemma ω8_ne_zero : ω8 ≠ 0 := Complex.exp_ne_zero _

lemma ω8_sq : ω8 ^ 2 = Complex.I := by
  unfold ω8
  rw [← Complex.exp_nat_mul]
  have h : ((2 : ℕ) : ℂ) * (↑Real.pi / 4 * Complex.I) = ↑Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

lemma ω8_pow_eight : ω8 ^ 8 = 1 := by
  rw [show 8 = 2 * 4 by norm_num, pow_mul, ω8_sq, Complex.I_pow_four]

lemma w8_add (a b : ZMod 8) : w8 (a + b) = w8 a * w8 b := by
  unfold w8
  rw [ZMod.val_add, pow_mod_of_pow_eq_one ω8_pow_eight, pow_add]

lemma w8_zero : w8 0 = 1 := by simp [w8]

lemma w8_neg_mul (k : ZMod 8) : w8 (-k) * w8 k = 1 := by
  rw [← w8_add, neg_add_cancel, w8_zero]

lemma w8_one : w8 1 = ω8 := by
  have : (1 : ZMod 8).val = 1 := rfl
  rw [w8, this, pow_one]

lemma w8_two : w8 2 = Complex.I := by
  have : (2 : ZMod 8).val = 2 := rfl
  simp [w8, this, ω8_sq]

lemma w8_four : w8 4 = -1 := by
  have : (4 : ZMod 8).val = 4 := rfl
  rw [w8, this, show 4 = 2 * 2 by norm_num, pow_mul, ω8_sq, Complex.I_sq]

/-- `[b] ∈ ℤ₈` for a bit `b`. -/
abbrev bc (b : ZMod 2) : ZMod 8 := bitCast b

lemma bc_zero : bc 0 = 0 := by simp [bc, bitCast]

lemma bc_one : bc 1 = 1 := by simp [bc, bitCast, ZMod.val_one]

/-! ### The group of admissible phase exponents -/

def thGens (n : ℕ) : Set (Bits n → ZMod 8) :=
  {θ | θ = (fun _ => 1) ∨ (∃ i, θ = fun w => 2 * bc (w i)) ∨
    (∃ i j, i < j ∧ θ = fun w => 4 * (bc (w i) * bc (w j)))}

def Th (n : ℕ) : AddSubgroup (Bits n → ZMod 8) := AddSubgroup.closure (thGens n)

lemma th_one : (fun _ => (1 : ZMod 8) : Bits n → ZMod 8) ∈ Th n :=
  AddSubgroup.subset_closure (Or.inl rfl)

lemma th_two (i : Fin n) : (fun w : Bits n => 2 * bc (w i)) ∈ Th n :=
  AddSubgroup.subset_closure (Or.inr (Or.inl ⟨i, rfl⟩))

lemma th_four_lt {i j : Fin n} (h : i < j) :
    (fun w : Bits n => 4 * (bc (w i) * bc (w j))) ∈ Th n :=
  AddSubgroup.subset_closure (Or.inr (Or.inr ⟨i, j, h, rfl⟩))

lemma th_four {i j : Fin n} (h : i ≠ j) :
    (fun w : Bits n => 4 * (bc (w i) * bc (w j))) ∈ Th n := by
  rcases lt_or_gt_of_ne h with h' | h'
  · exact th_four_lt h'
  · have e : (fun w : Bits n => 4 * (bc (w i) * bc (w j))) =
        fun w => 4 * (bc (w j) * bc (w i)) := by
      funext w; ring
    rw [e]; exact th_four_lt h'

lemma th_const (c : ZMod 8) : (fun _ => c : Bits n → ZMod 8) ∈ Th n := by
  have : (fun _ => c : Bits n → ZMod 8) = c.val • (fun _ => (1 : ZMod 8)) := by
    funext w; simp
  rw [this]; exact AddSubgroup.nsmul_mem _ th_one _

lemma th_four_self (i : Fin n) : (fun w : Bits n => 4 * bc (w i)) ∈ Th n := by
  have : (fun w : Bits n => 4 * bc (w i)) =
      (fun w : Bits n => 2 * bc (w i)) + (fun w : Bits n => 2 * bc (w i)) := by
    funext w; simp only [Pi.add_apply]; ring
  rw [this]; exact add_mem (th_two i) (th_two i)

lemma th_translate {θ : Bits n → ZMod 8} (hθ : θ ∈ Th n) (a : Bits n) :
    (fun w => θ (w + a)) ∈ Th n := by
  induction hθ using AddSubgroup.closure_induction with
  | mem θ h =>
    rcases h with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ <;> beta_reduce
    · exact th_one
    · rcases zmod2_cases (a i) with ha | ha
      · have e : (fun w : Bits n => 2 * bc ((w + a) i)) = fun w => 2 * bc (w i) := by
          funext w; simp [ha]
        rw [e]; exact th_two i
      · have e : (fun w : Bits n => 2 * bc ((w + a) i)) =
            (fun _ => (2 : ZMod 8)) - fun w => 2 * bc (w i) := by
          funext w; simp only [Pi.add_apply, Pi.sub_apply, ha]
          generalize w i = x; revert x; decide
        rw [e]; exact sub_mem (th_const 2) (th_two i)
    · have hij' : i ≠ j := hij.ne
      rcases zmod2_cases (a i) with ha | ha <;> rcases zmod2_cases (a j) with hb | hb
      · have e : (fun w : Bits n => 4 * (bc ((w + a) i) * bc ((w + a) j))) =
            fun w => 4 * (bc (w i) * bc (w j)) := by
          funext w; simp [ha, hb]
        rw [e]; exact th_four hij'
      · have e : (fun w : Bits n => 4 * (bc ((w + a) i) * bc ((w + a) j))) =
            (fun w => 4 * (bc (w i) * bc (w j))) + (fun w => 4 * bc (w i)) := by
          funext w; simp only [Pi.add_apply, ha, hb]
          generalize w i = x; generalize w j = y; revert x y; decide
        rw [e]; exact add_mem (th_four hij') (th_four_self i)
      · have e : (fun w : Bits n => 4 * (bc ((w + a) i) * bc ((w + a) j))) =
            (fun w => 4 * (bc (w i) * bc (w j))) + (fun w => 4 * bc (w j)) := by
          funext w; simp only [Pi.add_apply, ha, hb]
          generalize w i = x; generalize w j = y; revert x y; decide
        rw [e]; exact add_mem (th_four hij') (th_four_self j)
      · have e : (fun w : Bits n => 4 * (bc ((w + a) i) * bc ((w + a) j))) =
            (fun w => 4 * (bc (w i) * bc (w j))) + (fun w => 4 * bc (w i)) +
              (fun w => 4 * bc (w j)) + (fun _ => 4) := by
          funext w; simp only [Pi.add_apply, ha, hb]
          generalize w i = x; generalize w j = y; revert x y; decide
        rw [e]
        exact add_mem (add_mem (add_mem (th_four hij') (th_four_self i)) (th_four_self j))
          (th_const 4)
  | zero => exact zero_mem _
  | add θ₁ θ₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | neg θ _ h => exact neg_mem h

/-! ### Monomial matrices -/

lemma Xs_zero : (Xs (0 : Bits n)) = 1 := by
  ext y x; simp [Xs, Matrix.one_apply]

lemma Xs_mul_diagonal (a : Bits n) (d : Bits n → ℂ) :
    Xs a * Matrix.diagonal d = Matrix.diagonal (fun w => d (w + a)) * Xs a := by
  ext y x
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Xs, Matrix.of_apply]
  split_ifs with h
  · subst h; simp [add_assoc, add_self_bits]
  · simp

lemma Xs_mul_Xs (a b : Bits n) : Xs a * Xs b = Xs (a + b) := by
  ext y x
  simp only [Xs, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rw [add_assoc, add_comm b a]

lemma diag_X_mul (d₁ d₂ : Bits n → ℂ) (a₁ a₂ : Bits n) :
    Matrix.diagonal d₁ * Xs a₁ * (Matrix.diagonal d₂ * Xs a₂) =
      Matrix.diagonal (fun w => d₁ w * d₂ (w + a₁)) * Xs (a₁ + a₂) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Xs a₁), Xs_mul_diagonal, Matrix.mul_assoc,
    Xs_mul_Xs, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]

/-- `g = diag(ω₈^θ) X(a)` with an admissible phase exponent `θ`. -/
def IsPM (g : Mat n) : Prop :=
  ∃ (a : Bits n) (θ : Bits n → ZMod 8), θ ∈ Th n ∧
    g = Matrix.diagonal (fun w => w8 (θ w)) * Xs a

lemma isPM_mul {g h : Mat n} (hg : IsPM g) (hh : IsPM h) : IsPM (g * h) := by
  obtain ⟨a₁, θ₁, h₁, rfl⟩ := hg
  obtain ⟨a₂, θ₂, h₂, rfl⟩ := hh
  refine ⟨a₁ + a₂, θ₁ + fun w => θ₂ (w + a₁), add_mem h₁ (th_translate h₂ a₁), ?_⟩
  rw [diag_X_mul]
  congr 2
  funext w
  simp only [Pi.add_apply, w8_add]

lemma inv_form {u : (Mat n)ˣ} {a : Bits n} {θ : Bits n → ZMod 8}
    (e : (u : Mat n) = Matrix.diagonal (fun w => w8 (θ w)) * Xs a) :
    ((u⁻¹ : (Mat n)ˣ) : Mat n) = Matrix.diagonal (fun w => w8 (-θ (w + a))) * Xs a := by
  apply Units.inv_eq_of_mul_eq_one_left
  rw [e, diag_X_mul, add_self_bits, Xs_zero, Matrix.mul_one]
  have : (fun w => w8 (-θ (w + a)) * w8 (θ (w + a))) = fun _ => (1 : ℂ) := by
    funext w; exact w8_neg_mul _
  rw [this, Matrix.diagonal_one]

lemma isPM_inv (u : (Mat n)ˣ) (hu : IsPM (u : Mat n)) : IsPM ((u⁻¹ : (Mat n)ˣ) : Mat n) := by
  obtain ⟨a, θ, hθ, e⟩ := hu
  exact ⟨a, fun w => -θ (w + a), neg_mem (th_translate hθ a), inv_form e⟩

lemma isPM_gen (U : Mat n) (hU : U ∈ dcpGens n) : IsPM U := by
  rcases hU with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · refine ⟨0, fun _ => 1, th_one, ?_⟩
    beta_reduce
    rw [Xs_zero, Matrix.mul_one]
    ext y x
    simp [Matrix.diagonal_apply, Matrix.one_apply, w8_one]
  · refine ⟨eb i, fun _ => 0, zero_mem _, ?_⟩
    beta_reduce
    simp only [w8_zero, Matrix.diagonal_one, Matrix.one_mul]
    rfl
  · refine ⟨0, fun w => 2 * bc (w i), th_two i, ?_⟩
    beta_reduce
    rw [Xs_zero, Matrix.mul_one]
    unfold Sq
    congr 1
    funext w
    rcases zmod2_cases (w i) with h | h <;> simp [h, bc_zero, bc_one, w8_two, w8_zero]
  · refine ⟨0, fun w => 4 * (bc (w i) * bc (w j)), th_four hij, ?_⟩
    beta_reduce
    rw [Xs_zero, Matrix.mul_one]
    unfold CZ
    congr 1
    funext w
    rcases zmod2_cases (w i) with h | h <;> rcases zmod2_cases (w j) with h' | h' <;>
      simp [h, h', bc_zero, bc_one, w8_four, w8_zero]

lemma dcp_isPM {g : (Mat n)ˣ} (hg : g ∈ DCPGroup n) : IsPM (g : Mat n) := by
  induction hg using Subgroup.closure_induction with
  | mem u hu => exact isPM_gen _ hu
  | one => exact ⟨0, 0, zero_mem _, by simp [w8_zero, Xs_zero]⟩
  | mul a b _ _ ha hb => rw [Units.val_mul]; exact isPM_mul ha hb
  | inv a _ ha => exact isPM_inv a ha

noncomputable def dU (θ : Bits n → ZMod 8) : (Mat n)ˣ where
  val := Matrix.diagonal (fun w => w8 (θ w))
  inv := Matrix.diagonal (fun w => w8 (-θ w))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext w; rw [mul_comm]; exact w8_neg_mul _
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext w; exact w8_neg_mul _

lemma dU_mem {θ : Bits n → ZMod 8} (hθ : θ ∈ Th n) : dU θ ∈ DCPGroup n := by
  induction hθ using AddSubgroup.closure_induction with
  | mem θ h =>
    apply Subgroup.subset_closure
    show (dU θ : Mat n) ∈ dcpGens n
    rcases h with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · left
      ext y x
      simp [dU, Matrix.diagonal_apply, Matrix.one_apply, w8_one]
    · right; right; left
      refine ⟨i, ?_⟩
      show Matrix.diagonal _ = Sq i
      unfold Sq
      congr 1
      funext w
      rcases zmod2_cases (w i) with h | h <;> simp [h, bc_zero, bc_one, w8_two, w8_zero]
    · right; right; right
      refine ⟨i, j, hij.ne, ?_⟩
      show Matrix.diagonal _ = CZ i j
      unfold CZ
      congr 1
      funext w
      rcases zmod2_cases (w i) with h | h <;> rcases zmod2_cases (w j) with h' | h' <;>
        simp [h, h', bc_zero, bc_one, w8_four, w8_zero]
  | zero =>
    have : dU (0 : Bits n → ZMod 8) = 1 :=
      Units.ext (by simp [dU, w8_zero])
    rw [this]; exact one_mem _
  | add θ₁ θ₂ _ _ h₁ h₂ =>
    have : dU (θ₁ + θ₂) = dU θ₁ * dU θ₂ := by
      apply Units.ext
      simp only [dU, Units.val_mul, Matrix.diagonal_mul_diagonal, Pi.add_apply, w8_add]
    rw [this]; exact mul_mem h₁ h₂
  | neg θ _ h =>
    have : dU (-θ) = (dU θ)⁻¹ := Units.ext rfl
    rw [this]; exact inv_mem h

def XU (a : Bits n) : (Mat n)ˣ where
  val := Xs a
  inv := Xs a
  val_inv := by rw [Xs_mul_Xs, add_self_bits, Xs_zero]
  inv_val := by rw [Xs_mul_Xs, add_self_bits, Xs_zero]

lemma XU_mem (a : Bits n) : XU a ∈ DCPGroup n := by
  refine Pi.single_induction (fun a => XU a ∈ DCPGroup n) a ?_ ?_ ?_
  · have : XU (0 : Bits n) = 1 := Units.ext Xs_zero
    rw [this]; exact one_mem _
  · intro f g hf hg
    have : XU (f + g) = XU f * XU g := Units.ext (Xs_mul_Xs f g).symm
    rw [this]; exact mul_mem hf hg
  · intro i m
    rcases zmod2_cases m with rfl | rfl
    · have : XU (Pi.single i (0 : ZMod 2) : Bits n) = 1 :=
        Units.ext (by simp only [Pi.single_zero]; exact Xs_zero)
      rw [this]; exact one_mem _
    · apply Subgroup.subset_closure
      show Xs (Pi.single i 1) ∈ dcpGens n
      right; left
      exact ⟨i, rfl⟩

lemma isPM_dcp {g : (Mat n)ˣ} (hg : IsPM (g : Mat n)) : g ∈ DCPGroup n := by
  obtain ⟨a, θ, hθ, e⟩ := hg
  have : g = dU θ * XU a := Units.ext (by rw [Units.val_mul, e]; rfl)
  rw [this]; exact mul_mem (dU_mem hθ) (XU_mem a)

lemma mem_dcp_iff (g : (Mat n)ˣ) : g ∈ DCPGroup n ↔ IsPM (g : Mat n) :=
  ⟨dcp_isPM, isPM_dcp⟩

lemma conj_ω8 : (starRingEnd ℂ) ω8 = w8 (-1) := by
  have h1 : (starRingEnd ℂ) ω8 * ω8 = 1 := by
    unfold ω8
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have : (starRingEnd ℂ) (↑Real.pi / 4 * Complex.I) + ↑Real.pi / 4 * Complex.I = 0 := by
      rw [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    rw [this, Complex.exp_zero]
  have h2 : w8 (-1) * ω8 = 1 := by rw [← w8_one, w8_neg_mul]
  exact mul_right_cancel₀ ω8_ne_zero (h1.trans h2.symm)

/-! ### Conjugation by CNOT and `T` gates -/

/-- The linear involution `w ↦ w ⊕ w_c e_t` underlying `CNOT_{c→t}`. -/
def Lc (c t : Fin n) (w : Bits n) : Bits n := w + Pi.single t (w c)

lemma Lc_apply_ne {c t i : Fin n} (h : i ≠ t) (w : Bits n) : Lc c t w i = w i := by
  simp [Lc, Pi.single_apply, h]

lemma Lc_apply_t (c t : Fin n) (w : Bits n) : Lc c t w t = w t + w c := by
  simp [Lc]

lemma Lc_add (c t : Fin n) (u v : Bits n) : Lc c t (u + v) = Lc c t u + Lc c t v := by
  unfold Lc
  rw [Pi.add_apply, Pi.single_add]
  abel

lemma Lc_Lc {c t : Fin n} (h : c ≠ t) (u : Bits n) : Lc c t (Lc c t u) = u := by
  have hc : Lc c t u c = u c := Lc_apply_ne h u
  unfold Lc at hc ⊢
  rw [hc, add_assoc, add_self_bits, add_zero]

lemma th_cnot {c t : Fin n} (hct : c ≠ t) {θ : Bits n → ZMod 8} (hθ : θ ∈ Th n) :
    (fun w => θ (Lc c t w)) ∈ Th n := by
  induction hθ using AddSubgroup.closure_induction with
  | mem θ h =>
    rcases h with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ <;> beta_reduce
    · exact th_one
    · by_cases hi : i = t
      · rw [hi]
        have e : (fun w : Bits n => 2 * bc (Lc c t w t)) =
            (fun w => 2 * bc (w t)) + (fun w => 2 * bc (w c)) +
              (fun w => 4 * (bc (w t) * bc (w c))) := by
          funext w
          simp only [Lc_apply_t, Pi.add_apply]
          generalize w t = x; generalize w c = y; revert x y; decide
        rw [e]
        exact add_mem (add_mem (th_two t) (th_two c)) (th_four (Ne.symm hct))
      · have e : (fun w : Bits n => 2 * bc (Lc c t w i)) = fun w => 2 * bc (w i) := by
          funext w; rw [Lc_apply_ne hi]
        rw [e]; exact th_two i
    · have hij' : i ≠ j := hij.ne
      by_cases hi : i = t
      · have hjt : j ≠ t := fun h => hij' (hi.trans h.symm)
        rw [hi]
        by_cases hjc : j = c
        · rw [hjc]
          have e : (fun w : Bits n => 4 * (bc (Lc c t w t) * bc (Lc c t w c))) =
              (fun w => 4 * (bc (w t) * bc (w c))) + (fun w => 4 * bc (w c)) := by
            funext w
            simp only [Lc_apply_t, Lc_apply_ne hct, Pi.add_apply]
            generalize w t = x; generalize w c = y; revert x y; decide
          rw [e]; exact add_mem (th_four (Ne.symm hct)) (th_four_self c)
        · have e : (fun w : Bits n => 4 * (bc (Lc c t w t) * bc (Lc c t w j))) =
              (fun w => 4 * (bc (w t) * bc (w j))) + (fun w => 4 * (bc (w c) * bc (w j))) := by
            funext w
            simp only [Lc_apply_t, Lc_apply_ne hjt, Pi.add_apply]
            generalize w t = x; generalize w j = y; generalize w c = z; revert x y z; decide
          rw [e]; exact add_mem (th_four (Ne.symm hjt)) (th_four (Ne.symm hjc))
      · by_cases hj : j = t
        · rw [hj]
          by_cases hic : i = c
          · rw [hic]
            have e : (fun w : Bits n => 4 * (bc (Lc c t w c) * bc (Lc c t w t))) =
                (fun w => 4 * (bc (w c) * bc (w t))) + (fun w => 4 * bc (w c)) := by
              funext w
              simp only [Lc_apply_t, Lc_apply_ne hct, Pi.add_apply]
              generalize w t = x; generalize w c = y; revert x y; decide
            rw [e]; exact add_mem (th_four hct) (th_four_self c)
          · have e : (fun w : Bits n => 4 * (bc (Lc c t w i) * bc (Lc c t w t))) =
                (fun w => 4 * (bc (w i) * bc (w t))) + (fun w => 4 * (bc (w i) * bc (w c))) := by
              funext w
              simp only [Lc_apply_t, Lc_apply_ne hi, Pi.add_apply]
              generalize w i = x; generalize w t = y; generalize w c = z; revert x y z; decide
            rw [e]; exact add_mem (th_four hi) (th_four hic)
        · have e : (fun w : Bits n => 4 * (bc (Lc c t w i) * bc (Lc c t w j))) =
              (fun w => 4 * (bc (w i) * bc (w j))) := by
            funext w
            rw [Lc_apply_ne hi, Lc_apply_ne hj]
          rw [e]; exact th_four hij'
  | zero => exact zero_mem _
  | add θ₁ θ₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | neg θ _ h => exact neg_mem h

lemma CNOT_apply (c t : Fin n) (y x : Bits n) : CNOT c t y x = if y = Lc c t x then 1 else 0 :=
  rfl

lemma CNOT_mul_apply {c t : Fin n} (h : c ≠ t) (A : Mat n) (y x : Bits n) :
    (CNOT c t * A) y x = A (Lc c t y) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Lc c t y)]
  · rw [CNOT_apply, if_pos (Lc_Lc h y).symm, one_mul]
  · intro u _ hu
    rw [CNOT_apply, if_neg (fun hy => hu (by rw [hy, Lc_Lc h])), zero_mul]
  · intro hh; exact absurd (Finset.mem_univ _) hh

lemma mul_CNOT_apply (c t : Fin n) (A : Mat n) (y x : Bits n) :
    (A * CNOT c t) y x = A y (Lc c t x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Lc c t x)]
  · rw [CNOT_apply, if_pos rfl, mul_one]
  · intro u _ hu; rw [CNOT_apply, if_neg hu, mul_zero]
  · intro hh; exact absurd (Finset.mem_univ _) hh

lemma CNOT_mul_self {c t : Fin n} (h : c ≠ t) : CNOT c t * CNOT c t = 1 := by
  ext y x
  rw [CNOT_mul_apply h, CNOT_apply, Matrix.one_apply]
  by_cases hyx : y = x
  · rw [if_pos (by rw [hyx]), if_pos hyx]
  · rw [if_neg (fun e => hyx (by rw [← Lc_Lc h y, e, Lc_Lc h])), if_neg hyx]

lemma CNOT_conj {c t : Fin n} (h : c ≠ t) (d : Bits n → ℂ) (a : Bits n) :
    CNOT c t * (Matrix.diagonal d * Xs a) * CNOT c t =
      Matrix.diagonal (fun w => d (Lc c t w)) * Xs (Lc c t a) := by
  ext y x
  rw [mul_CNOT_apply, CNOT_mul_apply h]
  simp only [Matrix.diagonal_mul, Xs, Matrix.of_apply]
  congr 1
  by_cases hyx : y = x + Lc c t a
  · have h2 : Lc c t y = Lc c t x + a := by rw [hyx, Lc_add, Lc_Lc h]
    rw [if_pos hyx, if_pos h2]
  · rw [if_neg hyx, if_neg]
    intro e
    apply hyx
    rw [← Lc_Lc h y, e, Lc_add, Lc_Lc h]

lemma isPM_cnot {c t : Fin n} (h : c ≠ t) {g : Mat n} (hg : IsPM g) :
    IsPM (CNOT c t * g * CNOT c t) := by
  obtain ⟨a, θ, hθ, rfl⟩ := hg
  exact ⟨Lc c t a, fun w => θ (Lc c t w), th_cnot h hθ, CNOT_conj h _ a⟩

lemma diag_conj (e d f : Bits n → ℂ) (a : Bits n) :
    Matrix.diagonal e * (Matrix.diagonal d * Xs a) * Matrix.diagonal f =
      Matrix.diagonal (fun w => e w * d w * f (w + a)) * Xs a := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Xs_mul_diagonal, ← Matrix.mul_assoc (Matrix.diagonal d),
    Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  congr 2
  funext w
  ring

lemma Tq_eq (j : Fin n) : Tq j = Matrix.diagonal (fun w => w8 (bc (w j))) := by
  unfold Tq
  congr 1
  funext w
  rcases zmod2_cases (w j) with h | h <;> simp [h, bc_zero, bc_one, w8_one, w8_zero]

lemma Tdg_eq (j : Fin n) : Tdg j = Matrix.diagonal (fun w => w8 (-bc (w j))) := by
  unfold Tdg
  congr 1
  funext w
  rcases zmod2_cases (w j) with h | h <;> simp [h, bc_zero, bc_one, w8_zero, conj_ω8]

lemma Tq_mul_Tdg (j : Fin n) : Tq j * Tdg j = 1 := by
  rw [Tq_eq, Tdg_eq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext w
  rw [mul_comm]
  exact w8_neg_mul _

lemma Tdg_mul_Tq (j : Fin n) : Tdg j * Tq j = 1 := by
  rw [Tq_eq, Tdg_eq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext w
  exact w8_neg_mul _

lemma th_tdelta (j : Fin n) (a : Bits n) :
    (fun w : Bits n => bc (w j) - bc ((w + a) j)) ∈ Th n := by
  rcases zmod2_cases (a j) with ha | ha
  · have e : (fun w : Bits n => bc (w j) - bc ((w + a) j)) = 0 := by
      funext w; simp [ha]
    rw [e]; exact zero_mem _
  · have e : (fun w : Bits n => bc (w j) - bc ((w + a) j)) =
        (fun w => 2 * bc (w j)) - (fun _ => 1) := by
      funext w
      simp only [Pi.add_apply, Pi.sub_apply, ha]
      generalize w j = x; revert x; decide
    rw [e]; exact sub_mem (th_two j) th_one

lemma isPM_Tconj (j : Fin n) {g : Mat n} (hg : IsPM g) : IsPM (Tq j * g * Tdg j) := by
  obtain ⟨a, θ, hθ, rfl⟩ := hg
  refine ⟨a, θ + fun w => bc (w j) - bc ((w + a) j), add_mem hθ (th_tdelta j a), ?_⟩
  rw [Tq_eq, Tdg_eq, diag_conj]
  congr 2
  funext w
  simp only [Pi.add_apply, sub_eq_add_neg, w8_add]
  ring

lemma isPM_Tdgconj (j : Fin n) {g : Mat n} (hg : IsPM g) : IsPM (Tdg j * g * Tq j) := by
  obtain ⟨a, θ, hθ, rfl⟩ := hg
  refine ⟨a, θ - fun w => bc (w j) - bc ((w + a) j), sub_mem hθ (th_tdelta j a), ?_⟩
  rw [Tq_eq, Tdg_eq, diag_conj]
  congr 2
  funext w
  simp only [Pi.sub_apply, sub_eq_add_neg, neg_add, neg_neg, w8_add]
  ring

lemma cd_normalizes {U : (Mat n)ˣ} (hU : U ∈ CDGroup n) : U ∈ Subgroup.normalizer (DCPGroup n : Set (Mat n)ˣ) := by
  refine (Subgroup.closure_le _).mpr ?_ hU
  intro u hu
  rcases hu with h | ⟨j, h⟩ | ⟨c, t, hct, h⟩ | ⟨j, h⟩
  · exact Subgroup.le_normalizer (Subgroup.subset_closure (Or.inl h))
  · exact Subgroup.le_normalizer (Subgroup.subset_closure (Or.inr (Or.inl ⟨j, h⟩)))
  · have hinv : ((u⁻¹ : (Mat n)ˣ) : Mat n) = CNOT c t := by
      apply Units.inv_eq_of_mul_eq_one_right; rw [h]; exact CNOT_mul_self hct
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    intro g
    rw [mem_dcp_iff, mem_dcp_iff, Units.val_mul, Units.val_mul, h, hinv]
    constructor
    · exact isPM_cnot hct
    · intro hg
      have h2 := isPM_cnot hct hg
      rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, CNOT_mul_self hct, Matrix.one_mul,
        Matrix.mul_assoc, CNOT_mul_self hct, Matrix.mul_one] at h2
  · have hinv : ((u⁻¹ : (Mat n)ˣ) : Mat n) = Tdg j := by
      apply Units.inv_eq_of_mul_eq_one_right; rw [h]; exact Tq_mul_Tdg j
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    intro g
    rw [mem_dcp_iff, mem_dcp_iff, Units.val_mul, Units.val_mul, h, hinv]
    constructor
    · exact isPM_Tconj j
    · intro hg
      have h2 := isPM_Tdgconj j hg
      rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, Tdg_mul_Tq j, Matrix.one_mul,
        Matrix.mul_assoc, Tdg_mul_Tq j, Matrix.mul_one] at h2

/-! ### Pauli operators are DCP operators -/

lemma fourB_add (a b : ZMod 2) : (4 * bc (a + b) : ZMod 8) = 4 * bc a + 4 * bc b := by
  revert a b; decide

def fourBH : ZMod 2 →+ ZMod 8 where
  toFun b := 4 * bc b
  map_zero' := by simp [bc_zero]
  map_add' := fourB_add

lemma th_dot (b : Bits n) : (fun w : Bits n => 4 * bc (dot b w)) ∈ Th n := by
  have e : (fun w : Bits n => 4 * bc (dot b w)) =
      ∑ i, (fun w : Bits n => 4 * bc (b i * w i)) := by
    funext w
    rw [Finset.sum_apply]
    exact map_sum fourBH (fun i => b i * w i) Finset.univ
  rw [e]
  refine AddSubgroup.sum_mem _ (fun i _ => ?_)
  rcases zmod2_cases (b i) with hb | hb
  · have e2 : (fun w : Bits n => 4 * bc (b i * w i)) = 0 := by
      funext w; simp [hb, bc_zero]
    rw [e2]; exact zero_mem _
  · have e2 : (fun w : Bits n => 4 * bc (b i * w i)) = fun w => 4 * bc (w i) := by
      funext w; simp [hb]
    rw [e2]; exact th_four_self i

lemma w8_two_mul (c : ℕ) : w8 (2 * (c : ZMod 8)) = Complex.I ^ c := by
  unfold w8
  have e : (2 * (c : ZMod 8)) = ((2 * c : ℕ) : ZMod 8) := by simp
  rw [e, ZMod.val_natCast, pow_mod_of_pow_eq_one ω8_pow_eight, pow_mul, ω8_sq]

lemma w8_four_bc (x : ZMod 2) : w8 (4 * bc x) = (-1 : ℂ) ^ x.val := by
  rcases zmod2_cases x with h | h
  · simp [h, bc_zero, w8_zero]
  · have hv : (1 : ZMod 2).val = 1 := rfl
    rw [h, bc_one, mul_one, w8_four, hv, pow_one]

lemma pauli_isPM {P : Mat n} (hP : P ∈ PauliSet n) : IsPM P := by
  obtain ⟨c, a, b, rfl⟩ := hP
  have hθ : (fun w : Bits n => 2 * ((c : ℕ) : ZMod 8) + 4 * bc (dot b (w + a))) ∈ Th n := by
    have e : (fun w : Bits n => 2 * ((c : ℕ) : ZMod 8) + 4 * bc (dot b (w + a))) =
        (fun _ : Bits n => 2 * ((c : ℕ) : ZMod 8)) + fun w => 4 * bc (dot b (w + a)) := rfl
    rw [e]
    exact add_mem (th_const (2 * ((c : ℕ) : ZMod 8))) (th_translate (th_dot b) a)
  refine ⟨a, fun w => 2 * ((c : ℕ) : ZMod 8) + 4 * bc (dot b (w + a)), hθ, ?_⟩
  beta_reduce
  rw [Zs, Xs_mul_diagonal, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
  congr 2
  funext w
  rw [w8_add, w8_two_mul, w8_four_bc]
  try rfl

lemma pauli_mem {U : (Mat n)ˣ} (hU : (U : Mat n) ∈ PauliSet n) : U ∈ DCPGroup n :=
  isPM_dcp (pauli_isPM hU)

/-! ### Conjugating a DCP stabilizer group -/

lemma dstab_conj {U : (Mat n)ˣ} (hN : U ∈ Subgroup.normalizer (DCPGroup n : Set (Mat n)ˣ)) (ψ : Bits n → ℂ) :
    Dstab ((U : Mat n).mulVec ψ) = (Dstab ψ).map (MulAut.conj U).toMonoidHom := by
  have hNi := Subgroup.mem_normalizer_iff.mp hN
  ext k
  rw [Subgroup.mem_map]
  constructor
  · intro hk
    obtain ⟨hkD, hkfix⟩ := Subgroup.mem_inf.mp hk
    refine ⟨U⁻¹ * k * U, Subgroup.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [hNi]
      have e : U * (U⁻¹ * k * U) * U⁻¹ = k := by group
      rw [e]; exact hkD
    · intro v hv
      rw [Set.mem_singleton_iff] at hv
      rw [hv]
      have hk1 : (k : Mat n).mulVec ((U : Mat n).mulVec ψ) = (U : Mat n).mulVec ψ :=
        hkfix _ rfl
      rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hk1,
        Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    · show U * (U⁻¹ * k * U) * U⁻¹ = k
      group
  · rintro ⟨k', hk', rfl⟩
    obtain ⟨hkD, hkfix⟩ := Subgroup.mem_inf.mp hk'
    refine Subgroup.mem_inf.mpr ⟨(hNi k').mp hkD, ?_⟩
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    rw [hv]
    have hk1 : (k' : Mat n).mulVec ψ = ψ := hkfix _ rfl
    have hUU : ((U⁻¹ : (Mat n)ˣ) : Mat n).mulVec ((U : Mat n).mulVec ψ) = ψ := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    show ((U * k' * U⁻¹ : (Mat n)ˣ) : Mat n).mulVec ((U : Mat n).mulVec ψ) = (U : Mat n).mulVec ψ
    rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUU, hk1]

end P2M_bdd1d8ee

open P2M_bdd1d8ee

theorem solution {n : ℕ} (ψ : Bits n → ℂ) (hψ : IsUnitVec ψ) {m : ℕ}
    (g : Fin m → (Mat n)ˣ) (hD : Dstab ψ = Subgroup.closure (Set.range g)) (U : (Mat n)ˣ)
    (hU : (U : Mat n) ∈ PauliSet n ∨ (∃ c t, c ≠ t ∧ (U : Mat n) = CNOT c t) ∨
      (∃ j, (U : Mat n) = Tq j) ∨ (∃ j, (U : Mat n) = Tdg j)) :
    (∀ i, U * g i * U⁻¹ ∈ DCPGroup n) ∧
      Dstab ((U : Mat n).mulVec ψ) = Subgroup.closure (Set.range fun i => U * g i * U⁻¹) := by
  have hN : U ∈ Subgroup.normalizer (DCPGroup n : Set (Mat n)ˣ) := by
    rcases hU with hP | ⟨c, t, hct, hc⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Subgroup.le_normalizer (pauli_mem hP)
    · apply cd_normalizes
      apply Subgroup.subset_closure
      show (U : Mat n) ∈ cdGens n
      exact Or.inr (Or.inr (Or.inl ⟨c, t, hct, hc⟩))
    · apply cd_normalizes
      apply Subgroup.subset_closure
      show (U : Mat n) ∈ cdGens n
      exact Or.inr (Or.inr (Or.inr ⟨j, hj⟩))
    · apply cd_normalizes
      rw [← inv_inv U]
      apply inv_mem
      apply Subgroup.subset_closure
      show ((U⁻¹ : (Mat n)ˣ) : Mat n) ∈ cdGens n
      refine Or.inr (Or.inr (Or.inr ⟨j, ?_⟩))
      apply Units.inv_eq_of_mul_eq_one_right
      rw [hj]; exact Tdg_mul_Tq j
  have hNi := Subgroup.mem_normalizer_iff.mp hN
  refine ⟨fun i => ?_, ?_⟩
  · have hgi : g i ∈ Dstab ψ := by rw [hD]; exact Subgroup.subset_closure ⟨i, rfl⟩
    exact (hNi (g i)).mp (Subgroup.mem_inf.mp hgi).1
  · have hrange : (Set.range fun i => U * g i * U⁻¹) =
        (MulAut.conj U).toMonoidHom '' Set.range g := by
      rw [← Set.range_comp]; rfl
    rw [hrange, ← MonoidHom.map_closure, ← hD]
    exact dstab_conj hN ψ
