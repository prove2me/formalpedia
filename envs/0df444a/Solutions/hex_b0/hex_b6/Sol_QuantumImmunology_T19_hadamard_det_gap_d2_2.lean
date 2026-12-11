-- Prove2me | solution 2 for QuantumImmunology.T19_hadamard_det_gap_d2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:55:57.447169+00:00
-- url     : https://prove2.me/submissions/11f0e23a-3f6e-4883-831f-6e59c48a264b

import Theorems.hex_85.hex_80.Thm_QuantumImmunology_sq_nonneg

open QuantumImmunology

theorem solution (a d b c : Int) :
    a * d - (a * d - (b * b + c * c)) = b * b + c * c ∧ 0 ≤ b * b + c * c := by
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  refine ⟨by omega, by omega⟩
