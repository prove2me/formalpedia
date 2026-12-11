-- Prove2me | solution 1 for QuantumCloningEstimation.clone_plus_anticlone_strict_tradeoff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:15:50.082206+00:00
-- url     : https://prove2.me/submissions/99f32dce-812a-43ab-ba88-77aa9c48058a

import Theorems.hex_8b.hex_06.Thm_QuantumCloningEstimation_mul_pos_int
import Theorems.hex_7e.hex_8a.Thm_QuantumCloningEstimation_sq_nonneg_int

open QuantumCloningEstimation

theorem solution (d w1 w2 : Int)
    (hd : 2 ≤ d) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    0 < d * d * (w1 + w2) * (w1 + w2) - 4 * w1 * w2 ∧
    d * d * (w1 + w2) * (w1 + w2) - 4 * w1 * w2 < d * d * (w1 + w2) * (w1 + w2) := by
  have h4 : 0 < 4 * w1 * w2 := mul_pos_int (by omega) hw2
  have hd2_ge4 : 4 ≤ d * d := by
    have : 0 ≤ (d - 2) * (d + 2) := Int.mul_nonneg (by omega) (by omega)
    have : d * d - 4 = (d - 2) * (d + 2) := by grind
    omega
  have hsq : 4 * w1 * w2 ≤ (w1 + w2) * (w1 + w2) := by
    have : 0 ≤ (w1 - w2) * (w1 - w2) := sq_nonneg_int (w1 - w2)
    have : (w1 + w2) * (w1 + w2) - 4 * w1 * w2 = (w1 - w2) * (w1 - w2) := by grind
    omega
  have hbig : 4 * ((w1 + w2) * (w1 + w2)) ≤ d * d * ((w1 + w2) * (w1 + w2)) := by
    have : 0 ≤ (d * d - 4) * ((w1 + w2) * (w1 + w2)) :=
      Int.mul_nonneg (by omega) (sq_nonneg_int _)
    have : d * d * ((w1 + w2) * (w1 + w2)) - 4 * ((w1 + w2) * (w1 + w2))
        = (d * d - 4) * ((w1 + w2) * (w1 + w2)) := by grind
    omega
  have hassoc : d * d * (w1 + w2) * (w1 + w2) = d * d * ((w1 + w2) * (w1 + w2)) := by grind
  omega
