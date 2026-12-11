-- Prove2me | solution 1 for QuantumCloningEstimation.univ_asymmetric_1to2_discriminant_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:12:23.240404+00:00
-- url     : https://prove2.me/submissions/00189471-7d63-41c5-88b0-441a3786df47

import Theorems.hex_8b.hex_06.Thm_QuantumCloningEstimation_mul_pos_int
import Theorems.hex_7e.hex_8a.Thm_QuantumCloningEstimation_sq_nonneg_int

open QuantumCloningEstimation

theorem solution (d w1 w2 : Int)
    (hd : 2 ≤ d) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    0 < (w1 - w2) * (w1 - w2) * (d * d) + 4 * w1 * w2 ∧
    (w1 - w2) * (w1 - w2) * (d * d) + 4 * w1 * w2 < (w1 + w2) * (w1 + w2) * (d * d) := by
  have hd2 : 0 < d * d := mul_pos_int (by omega) (by omega)
  have h1 : 0 ≤ (w1 - w2) * (w1 - w2) * (d * d) := Int.mul_nonneg (sq_nonneg_int _) (by omega)
  have h2 : 0 < 4 * w1 * w2 := mul_pos_int (by omega) hw2
  refine ⟨by omega, ?_⟩
  have hdiff : (w1 + w2) * (w1 + w2) * (d * d) - ((w1 - w2) * (w1 - w2) * (d * d) + 4 * w1 * w2)
      = 4 * w1 * w2 * (d * d - 1) := by grind
  have hd2_ge4 : 4 ≤ d * d := by
    have : 0 ≤ (d - 2) * (d + 2) := Int.mul_nonneg (by omega) (by omega)
    have : d * d - 4 = (d - 2) * (d + 2) := by grind
    omega
  have hpos : 0 < 4 * w1 * w2 * (d * d - 1) := mul_pos_int h2 (by omega)
  omega
