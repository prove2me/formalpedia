-- Prove2me | solution 1 for BoundedRandDistortion.claim_B_3_consistent_pruned_bound
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:04:52.28079+00:00
-- url     : https://prove2.me/submissions/8d623ca9-62f2-41c3-9bac-7b08a690622b

import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam
import Theorems.hex_3a.hex_be.Thm_BoundedRandDistortion_claim_B_1_pruned_regular_bound

open BoundedRandDistortion

private theorem log_bounds (k : ℕ) (hk : 7 ≤ k) : 0 < Lk k ∧ Lk k ≤ 1 / 8 := by
  have h : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  unfold Lk
  refine ⟨div_pos (Real.log_pos (by linarith)) hp, (div_le_iff₀ hp).mpr ?_⟩
  rw [show (k : ℝ) / 4 = (k / 8 : ℝ) * 2 by ring,
    Real.log_mul (by positivity) (by norm_num)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < (k / 8 : ℝ) by positivity),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem solution (k : ℕ) (hk : 7 ≤ k) :
    (1 + 2 * lam (1 / 2 + 1 / 9 * Lk k) k (1 / (k : ℝ))) * (1 + 4 * (1 / 24 * Lk k)) ≤
      3 - 1 / 2 * Lk k + Lk k ^ 2 := by
  obtain ⟨hx, hx'⟩ := log_bounds k hk
  have h := (claim_B_1_pruned_regular_bound k hk).1
  refine (mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ 1 + 4 * (1 / 24 * Lk k))).trans ?_
  nlinarith [mul_nonneg (sq_nonneg (Lk k)) (show 0 ≤ 1 - Lk k by linarith)]
