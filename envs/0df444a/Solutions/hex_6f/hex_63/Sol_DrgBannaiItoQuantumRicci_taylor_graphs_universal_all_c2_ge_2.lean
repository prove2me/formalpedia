-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.taylor_graphs_universal_all_c2_ge_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:38:14.289357+00:00
-- url     : https://prove2.me/submissions/5855b7ec-cc18-4272-a0e4-4fc6a3c7ab71

import Mathlib

theorem solution (c2 k : Int)
    (hc2 : c2 ≥ 2) (hkl : k ≥ c2 + 1) (hku : k ≤ 3 * c2 - 1) :
    let v := 2 * (k + 1)
    let a1 := k - 1 - c2
    (2 * k * c2 - 4 * k + 4 * c2 - a1 * a1) * v > 4 * c2 ∧
    ((2 * (16 : Int) * 8 - 4 * 16 + 4 * 8 - 6 * 6) * 35 > 4 * 8) ∧
    ((2 * (28 : Int) * 12 - 4 * 28 + 4 * 12 - 12 * 12) * 64 > 4 * 12) := by
  intro v a1
  refine ⟨?_, by norm_num, by norm_num⟩
  simp only [v, a1]
  nlinarith [mul_nonneg (sub_nonneg.2 hkl) (sub_nonneg.2 hku), mul_nonneg (sub_nonneg.2 hc2) (sub_nonneg.2 hkl), mul_nonneg (sub_nonneg.2 hc2) (sub_nonneg.2 hku), mul_nonneg (mul_nonneg (sub_nonneg.2 hkl) (sub_nonneg.2 hku)) (sub_nonneg.2 hc2)]
