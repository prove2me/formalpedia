-- Prove2me | solution 1 for mo_94143
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T13:40:47.22315+00:00
-- url     : https://prove2.me/submissions/65671e4f-40ed-4e27-92eb-ed66793776f8

import Mathlib
set_option autoImplicit false
namespace Q4mo
theorem part1 (k : ℕ) : ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have h : (k+1)*(k+1+1) = k*(k+1) + 2*(k+1) := by ring
    have h2 : (k+1)*(k+1+1)/2 = k*(k+1)/2 + (k+1) := by rw [h]; omega
    rw [h2, pow_add]
    simp only [Nat.cast_one, pow_one, one_pow, sub_sub_cancel]
    ring
theorem main : (∀ k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) ∧
    Summable (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) := by
  refine ⟨part1, ?_⟩
  simp_rw [part1]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (summable_geometric_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num))
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have : k ≤ k*(k+1)/2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · apply Nat.le_div_iff_mul_le (by norm_num) |>.mpr
      nlinarith
  exact this
end Q4mo
theorem solution : (∀ k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) ∧
    Summable (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) := Q4mo.main
