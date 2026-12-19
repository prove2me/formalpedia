-- Prove2me | solution 1 for ProperEqExtensive.L41.geom_tsum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:06:20.482972+00:00
-- url     : https://prove2.me/submissions/6197a52c-e644-4ebf-b79b-9b4dc14c4beb

import Mathlib

namespace ProperEqExtensive.L41

theorem geom_tsum' (εh : ℝ) (h0 : 0 ≤ εh) (h1 : εh ≤ 1 / 3) (k : ℕ) :
    ∑' n : ℕ, εh ^ (k + 1 + n) = εh ^ (k + 1) / (1 - εh) ∧
      εh ^ k / 2 ≤ εh ^ k - εh ^ (k + 1) / (1 - εh) := by
  have hlt : εh < 1 := by linarith
  constructor
  · simp_rw [pow_add εh (k + 1)]
    rw [tsum_mul_left, tsum_geometric_of_lt_one h0 hlt, div_eq_mul_inv]
  · have hpos : 0 < 1 - εh := by linarith
    have hk : 0 ≤ εh ^ k := pow_nonneg h0 k
    rw [pow_succ, le_sub_iff_add_le, div_add_div _ _ (by norm_num) hpos.ne', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hk h0]

end ProperEqExtensive.L41

theorem solution (εh : ℝ) (h0 : 0 ≤ εh) (h1 : εh ≤ 1 / 3) (k : ℕ) :
    ∑' n : ℕ, εh ^ (k + 1 + n) = εh ^ (k + 1) / (1 - εh) ∧
      εh ^ k / 2 ≤ εh ^ k - εh ^ (k + 1) / (1 - εh) :=
  ProperEqExtensive.L41.geom_tsum' εh h0 h1 k
