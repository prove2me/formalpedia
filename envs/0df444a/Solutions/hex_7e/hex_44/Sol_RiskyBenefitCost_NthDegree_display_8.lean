-- Prove2me | solution 1 for RiskyBenefitCost.NthDegree.display_8
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:48.893856+00:00
-- url     : https://prove2.me/submissions/be6ec892-3d65-41d1-862a-67a9dedbcca2

import Mathlib
import Definitions.hex_1d.hex_0a.Def_RiskyBenefitCost_NthDegree_Model

open RiskyBenefitCost.NthDegree

theorem solution (N : ℕ) (hN : 1 ≤ N) (U : ℝ → ℝ) (z0 w : ℝ) (hz0 : 0 ≤ z0)
    (hRA_N : 0 < (-1 : ℝ) ^ (N + 1) * iteratedDeriv N U w)
    (hRA_N1 : 0 ≤ (-1 : ℝ) ^ (N + 2) * iteratedDeriv (N + 1) U w)
    (hrel : relRiskAversion N U w < N) :
    (w - z0) * (-1 : ℝ) ^ (N + 2) * iteratedDeriv (N + 1) U w
        - N * (-1 : ℝ) ^ (N + 1) * iteratedDeriv N U w
      = (-1 : ℝ) ^ (N + 1) * iteratedDeriv N U w * (relRiskAversion N U w - N)
        - z0 * (-1 : ℝ) ^ (N + 2) * iteratedDeriv (N + 1) U w ∧
    (w - z0) * (-1 : ℝ) ^ (N + 2) * iteratedDeriv (N + 1) U w
        - N * (-1 : ℝ) ^ (N + 1) * iteratedDeriv N U w < 0 := by
  have hd : iteratedDeriv N U w ≠ 0 := right_ne_zero_of_mul hRA_N.ne'
  have heq :
      (w - z0) * (-1 : ℝ) ^ (N + 2) * iteratedDeriv (N + 1) U w
          - N * (-1 : ℝ) ^ (N + 1) * iteratedDeriv N U w
        = (-1 : ℝ) ^ (N + 1) * iteratedDeriv N U w * (relRiskAversion N U w - N)
          - z0 * (-1 : ℝ) ^ (N + 2) * iteratedDeriv (N + 1) U w := by
    unfold relRiskAversion
    rw [pow_succ (-1 : ℝ) (N + 1)]
    field_simp [hd]
    ring
  refine ⟨heq, ?_⟩
  rw [heq, mul_assoc z0]
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg hRA_N (sub_neg.mpr hrel)).trans_le
    (mul_nonneg hz0 hRA_N1))
