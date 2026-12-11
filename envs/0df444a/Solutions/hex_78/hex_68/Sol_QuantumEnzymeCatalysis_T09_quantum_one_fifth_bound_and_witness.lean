-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T09_quantum_one_fifth_bound_and_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:01:38.726394+00:00
-- url     : https://prove2.me/submissions/0b76840e-da54-427d-b3d9-838a30dfb6c9

import Theorems.hex_60.hex_a3.Thm_QuantumEnzymeCatalysis_T08_quantum_one_fifth_identity
import Theorems.hex_fe.hex_97.Thm_QuantumEnzymeCatalysis_sq_nonneg

open QuantumEnzymeCatalysis

theorem solution (s : Int) :
    (4 * s + 1) * (4 * s + 1) ≤ 5 * (4 * (s * s) + 1) ∧
    (1 * 4 < 1 * 5) ∧ (1 * 3 < 1 * 4) := by
  have h := T08_quantum_one_fifth_identity s
  have hsq : 0 ≤ (s - 1) * (s - 1) := sq_nonneg (s - 1)
  refine ⟨by omega, by decide, by decide⟩
