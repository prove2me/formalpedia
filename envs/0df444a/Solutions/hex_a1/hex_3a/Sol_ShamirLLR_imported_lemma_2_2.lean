-- Prove2me | solution 1 for ShamirLLR.imported_lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T10:28:04.534367+00:00
-- url     : https://prove2.me/submissions/c240e25f-5dff-4361-bf8d-fbb732db7759

import Mathlib
import Definitions.hex_e8.hex_7c.Def_ShamirLLR_gowersU3

open Finset ComplexConjugate

namespace ShamirLLRBox

lemma sumsq_eq {α γ : Type*} [Fintype α] [Fintype γ] (φ : α → γ → ℂ) :
    (((∑ a, ‖∑ c, φ a c‖ ^ 2 : ℝ)) : ℂ) = ∑ c, ∑ c', ∑ a, φ a c * conj (φ a c') := by
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

/-- One Cauchy–Schwarz step that removes a factor bounded by `1`. -/
lemma cs_step {α γ : Type*} [Fintype α] [Fintype γ] (b : α → ℂ) (hb : ∀ a, ‖b a‖ ≤ 1)
    (φ : α → γ → ℂ) :
    ‖∑ a, b a * ∑ c, φ a c‖ ^ 2 ≤
      (Fintype.card α : ℝ) * ‖∑ c, ∑ c', ∑ a, φ a c * conj (φ a c')‖ := by
  rw [← sumsq_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖∑ a, b a * ∑ c, φ a c‖ ≤ ∑ a, ‖∑ c, φ a c‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb a)
  calc ‖∑ a, b a * ∑ c, φ a c‖ ^ 2 ≤ (∑ a, ‖∑ c, φ a c‖) ^ 2 := by gcongr
    _ ≤ _ := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α)) (f := fun a => ‖∑ c, φ a c‖)
      simpa using this

def e3 (β : Type*) : β × β × β ≃ (Fin 3 → β) where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun ω := (ω 0, ω 1, ω 2)
  left_inv _ := rfl
  right_inv ω := by ext i; fin_cases i <;> rfl

lemma e3_apply {β : Type*} (t : β × β × β) : e3 β t = ![t.1, t.2.1, t.2.2] := rfl

lemma cube_prod {A : Type*} [AddCommGroup A] (h : A → ℂ) (x : A) (u : Fin 3 → A) :
    ∏ ω : Fin 3 → Bool, (starRingEnd ℂ)^[(Finset.univ.filter (fun j => ω j = true)).card]
        (h (x + ∑ j, if ω j then u j else 0)) =
    h x * conj (h (x + u 0)) * conj (h (x + u 1)) * h (x + u 0 + u 1) * conj (h (x + u 2)) *
      h (x + u 0 + u 2) * h (x + u 1 + u 2) * conj (h (x + u 0 + u 1 + u 2)) := by
  have hc : ∀ ω : Fin 3 → Bool, (Finset.univ.filter (fun j => ω j = true)).card
      = (ω 0).toNat + (ω 1).toNat + (ω 2).toNat := by decide
  simp only [hc, Fin.sum_univ_three]
  rw [← (e3 Bool).prod_comp]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, e3_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  simp [Function.iterate_succ, add_assoc]
  ring

variable {A : Type*} [AddCommGroup A] [Fintype A]

omit [AddCommGroup A] in
lemma sum6 (f : A → A → A → A → A → A → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g =
      ∑ t : A × A × A × A × A × A, f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 := by
  simp only [Fintype.sum_prod_type]

/-- `(z₁, z₂, x, a, b, c) ↦ (z₃, z₃', z₁, z₁', z₂, z₂')` with `x = z₁ + z₂ + z₃` and
`a, b, c` the differences `z₁' - z₁`, `z₂' - z₂`, `z₃' - z₃`. -/
def cubeEquiv : (A × A × A × A × A × A) ≃ (A × A × A × A × A × A) where
  toFun t := (t.2.2.1 - t.1 - t.2.1, t.2.2.1 - t.1 - t.2.1 + t.2.2.2.2.2, t.1, t.1 + t.2.2.2.1,
    t.2.1, t.2.1 + t.2.2.2.2.1)
  invFun s := (s.2.2.1, s.2.2.2.2.1, s.2.2.1 + s.2.2.2.2.1 + s.1, s.2.2.2.1 - s.2.2.1,
    s.2.2.2.2.2 - s.2.2.2.2.1, s.2.1 - s.1)
  left_inv t := by
    obtain ⟨z₁, z₂, x, a, b, c⟩ := t
    ext <;> dsimp only <;> abel
  right_inv s := by
    obtain ⟨z₃, z₃', z₁, z₁', z₂, z₂'⟩ := s
    ext <;> dsimp only <;> abel

/-- The unnormalized Gowers cube sum. -/
noncomputable def Gs (h : A → ℂ) : ℂ :=
  ∑ x : A, ∑ u : Fin 3 → A,
      ∏ ω : Fin 3 → Bool, (starRingEnd ℂ)^[(Finset.univ.filter (fun j => ω j = true)).card]
        (h (x + ∑ j, if ω j then u j else 0))

lemma Gs_eq (h : A → ℂ) : Gs h = ∑ x, ∑ a, ∑ b, ∑ c,
    (h x * conj (h (x + a)) * conj (h (x + b)) * h (x + a + b) * conj (h (x + c)) *
      h (x + a + c) * h (x + b + c) * conj (h (x + a + b + c))) := by
  unfold Gs
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (e3 A).sum_comp]
  simp only [Fintype.sum_prod_type, cube_prod, e3_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

lemma main_bound (H : A → ℂ) (B₁ B₂ B₃ : A × A → ℂ)
    (hB₁ : ∀ z, ‖B₁ z‖ ≤ 1) (hB₂ : ∀ z, ‖B₂ z‖ ≤ 1) (hB₃ : ∀ z, ‖B₃ z‖ ≤ 1) :
    ‖∑ z₁ : A, ∑ z₂ : A, ∑ z₃ : A, H (z₁ + z₂ + z₃) * B₁ (z₂, z₃) * B₂ (z₁, z₃) * B₃ (z₁, z₂)‖ ^ 8
      ≤ (Fintype.card A : ℝ) ^ 20 * ‖Gs H‖ := by
  set N := (Fintype.card A : ℝ)
  set φ1 : A × A → A → ℂ := fun a z₁ => H (z₁ + a.1 + a.2) * B₂ (z₁, a.2) * B₃ (z₁, a.1)
  set b2 : (A × A) × A → ℂ := fun a => B₂ (a.1.1, a.2) * conj (B₂ (a.1.2, a.2))
  set φ2 : (A × A) × A → A → ℂ := fun a z₂ =>
    H (a.1.1 + z₂ + a.2) * conj (H (a.1.2 + z₂ + a.2)) * (B₃ (a.1.1, z₂) * conj (B₃ (a.1.2, z₂)))
  set b3 : (A × A) × (A × A) → ℂ := fun a =>
    B₃ (a.1.1, a.2.1) * conj (B₃ (a.1.2, a.2.1)) * conj (B₃ (a.1.1, a.2.2)) * B₃ (a.1.2, a.2.2)
  set φ3 : (A × A) × (A × A) → A → ℂ := fun a z₃ =>
    H (a.1.1 + a.2.1 + z₃) * conj (H (a.1.2 + a.2.1 + z₃)) * conj (H (a.1.1 + a.2.2 + z₃)) *
      H (a.1.2 + a.2.2 + z₃)
  have hS : ∑ z₁ : A, ∑ z₂ : A, ∑ z₃ : A, H (z₁ + z₂ + z₃) * B₁ (z₂, z₃) * B₂ (z₁, z₃) * B₃ (z₁, z₂)
      = ∑ a, B₁ a * ∑ z₁, φ1 a z₁ := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum, φ1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₃ _ => Finset.sum_congr rfl fun z₁ _ => ?_
    ring
  have hR1 : ∑ c, ∑ c', ∑ a, φ1 a c * conj (φ1 a c') = ∑ a, b2 a * ∑ z₂, φ2 a z₂ := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum, φ1, φ2, b2, map_mul]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₁' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₃ _ => Finset.sum_congr rfl fun z₂ _ => ?_
    ring
  have hR2 : ∑ c, ∑ c', ∑ a, φ2 a c * conj (φ2 a c') = ∑ a, b3 a * ∑ z₃, φ3 a z₃ := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum, φ2, φ3, b3, map_mul, Complex.conj_conj]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, c, 2, a]; rw [Finset.sum_comm]
    conv_lhs => enter [2, c]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hR3 : ∑ c, ∑ c', ∑ a, φ3 a c * conj (φ3 a c') = (N : ℂ) ^ 2 * Gs H := by
    simp only [Fintype.sum_prod_type, φ3, map_mul, Complex.conj_conj, Gs_eq]
    have hN2 : (N : ℂ) ^ 2 * ∑ x : A, ∑ a : A, ∑ b : A, ∑ c : A,
        (H x * conj (H (x + a)) * conj (H (x + b)) * H (x + a + b) * conj (H (x + c)) *
          H (x + a + c) * H (x + b + c) * conj (H (x + a + b + c))) =
        ∑ _z₁ : A, ∑ _z₂ : A, ∑ x : A, ∑ a : A, ∑ b : A, ∑ c : A,
        (H x * conj (H (x + a)) * conj (H (x + b)) * H (x + a + b) * conj (H (x + c)) *
          H (x + a + c) * H (x + b + c) * conj (H (x + a + b + c))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]; push_cast; ring
    rw [hN2, sum6, sum6]
    symm
    refine Fintype.sum_equiv cubeEquiv _ _ fun t => ?_
    obtain ⟨z₁, z₂, x, a, b, c⟩ := t
    simp only [cubeEquiv, Equiv.coe_fn_mk]
    rw [show z₁ + z₂ + (x - z₁ - z₂) = x by abel, show z₁ + a + z₂ + (x - z₁ - z₂) = x + a by abel,
      show z₁ + (z₂ + b) + (x - z₁ - z₂) = x + b by abel,
      show z₁ + a + (z₂ + b) + (x - z₁ - z₂) = x + a + b by abel,
      show z₁ + z₂ + (x - z₁ - z₂ + c) = x + c by abel,
      show z₁ + a + z₂ + (x - z₁ - z₂ + c) = x + a + c by abel,
      show z₁ + (z₂ + b) + (x - z₁ - z₂ + c) = x + b + c by abel,
      show z₁ + a + (z₂ + b) + (x - z₁ - z₂ + c) = x + a + b + c by abel]
    ring
  have hb2 : ∀ a, ‖b2 a‖ ≤ 1 := fun a => by
    simp only [b2, norm_mul, Complex.norm_conj]; exact mul_le_one₀ (hB₂ _) (norm_nonneg _) (hB₂ _)
  have hb3 : ∀ a, ‖b3 a‖ ≤ 1 := fun a => by
    simp only [b3, norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hB₃ _) (norm_nonneg _) (hB₃ _)) (norm_nonneg _)
      (hB₃ _)) (norm_nonneg _) (hB₃ _)
  have h1 := cs_step B₁ hB₁ φ1
  have h2 := cs_step b2 hb2 φ2
  have h3 := cs_step b3 hb3 φ3
  rw [← hS] at h1
  rw [← hR1] at h2
  rw [← hR2] at h3
  rw [hR3, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
  simp only [Fintype.card_prod] at h1 h2 h3
  push_cast at h1 h2 h3
  set s := ‖∑ z₁ : A, ∑ z₂ : A, ∑ z₃ : A, H (z₁ + z₂ + z₃) * B₁ (z₂, z₃) * B₂ (z₁, z₃) * B₃ (z₁, z₂)‖
  set r1 := ‖∑ c, ∑ c', ∑ a, φ1 a c * conj (φ1 a c')‖
  set r2 := ‖∑ c, ∑ c', ∑ a, φ2 a c * conj (φ2 a c')‖
  have hN : 0 ≤ N := by positivity
  calc s ^ 8 = (s ^ 2) ^ 4 := by ring
    _ ≤ (N * N * r1) ^ 4 := by gcongr
    _ = (N * N) ^ 4 * (r1 ^ 2) ^ 2 := by ring
    _ ≤ (N * N) ^ 4 * (N * N * N * r2) ^ 2 := by gcongr
    _ = (N * N) ^ 4 * (N * N * N) ^ 2 * r2 ^ 2 := by ring
    _ ≤ (N * N) ^ 4 * (N * N * N) ^ 2 * (N * N * (N * N) * (N ^ 2 * ‖Gs H‖)) := by gcongr
    _ = N ^ 20 * ‖Gs H‖ := by ring

end ShamirLLRBox

open ShamirLLRBox in
theorem solution (p : ℕ) [Fact p.Prime] {T : Type} [Fintype T] [DecidableEq T]
    [Nonempty T] (H : (T → ZMod p) → ℂ) (B₁ B₂ B₃ : (T → ZMod p) × (T → ZMod p) → ℂ)
    (hB₁ : ∀ z, ‖B₁ z‖ ≤ 1) (hB₂ : ∀ z, ‖B₂ z‖ ≤ 1) (hB₃ : ∀ z, ‖B₃ z‖ ≤ 1) :
    ‖((Fintype.card (T → ZMod p) : ℂ) ^ 3)⁻¹ *
        ∑ z₁ : T → ZMod p, ∑ z₂ : T → ZMod p, ∑ z₃ : T → ZMod p,
          H (z₁ + z₂ + z₃) * B₁ (z₂, z₃) * B₂ (z₁, z₃) * B₃ (z₁, z₂)‖ ≤ ShamirLLR.gowersU3 H := by
  have hmain := main_bound H B₁ B₂ B₃ hB₁ hB₂ hB₃
  set S := ∑ z₁ : T → ZMod p, ∑ z₂ : T → ZMod p, ∑ z₃ : T → ZMod p,
          H (z₁ + z₂ + z₃) * B₁ (z₂, z₃) * B₂ (z₁, z₃) * B₃ (z₁, z₂)
  set N := (Fintype.card (T → ZMod p) : ℝ)
  have hN : 0 < N := by positivity
  have hG : ShamirLLR.gowersU3 H = (‖Gs H‖ / N ^ 4) ^ ((1 : ℝ) / 8) := by
    unfold ShamirLLR.gowersU3 Gs
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_eq_div]
  rw [hG, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_eq_div]
  have hx : 0 ≤ ‖S‖ / N ^ 3 := by positivity
  rw [← Real.pow_rpow_inv_natCast hx (by norm_num : (8 : ℕ) ≠ 0)]
  have e8 : ((8 : ℕ) : ℝ)⁻¹ = 1 / 8 := by norm_num
  rw [e8]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  calc ‖S‖ ^ 8 * N ^ 4 ≤ N ^ 20 * ‖Gs H‖ * N ^ 4 := by gcongr
    _ = ‖Gs H‖ * N ^ (3 * 8) := by ring
