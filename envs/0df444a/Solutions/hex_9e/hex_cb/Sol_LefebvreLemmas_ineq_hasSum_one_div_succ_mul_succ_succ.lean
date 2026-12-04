-- Prove2me | solution 1 for LefebvreLemmas.ineq_hasSum_one_div_succ_mul_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:49:37.650523+00:00
-- url     : https://prove2.me/submissions/64ce41de-6eda-4d4b-b6f8-32723d697dfc

import Mathlib
set_option autoImplicit false
open Filter Topology
theorem solution : HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have hs (k : ℕ) : (∑ n ∈ Finset.range k, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) = 1 - 1 / ((k : ℝ) + 1) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      have h₁ : (k : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (k : ℝ) + 2 ≠ 0 := by positivity
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      field_simp [h₁, h₂] <;> ring
  simp_rw [hs]
  simpa using (Filter.Tendsto.const_sub (1 : ℝ) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
