-- Prove2me | solution 1 for QuantumCloningEstimation.clone_plus_conjugation_beats_kernel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:15:33.477738+00:00
-- url     : https://prove2.me/submissions/bc535198-e241-44fa-9593-ee786065e225

import Theorems.hex_8b.hex_06.Thm_QuantumCloningEstimation_mul_pos_int

open QuantumCloningEstimation

theorem solution (d w1 w2 : Int)
    (hd : 2 ≤ d) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    (w1 * d) * (w1 * d) + 4 * w2 * (w1 + w2) - (2 * w2 - w1 * d) * (2 * w2 - w1 * d)
      = 4 * w1 * w2 * (d + 1) ∧
    0 < 4 * w1 * w2 * (d + 1) := by
  have h1 : 0 < 4 * w1 * w2 := mul_pos_int (by omega) hw2
  have h2 : 0 < 4 * w1 * w2 * (d + 1) := mul_pos_int h1 (by omega)
  exact ⟨by grind, h2⟩
