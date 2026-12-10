-- Prove2me | solution 2 for QuantumMolecularMotors.T14_universal_dephasing_silencing_A_ge_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:16:03.729565+00:00
-- url     : https://prove2.me/submissions/03ee6070-16af-44c2-85cc-80e4850493ce

import Theorems.hex_9f.hex_2a.Thm_QuantumMolecularMotors_sq_nonneg

open QuantumMolecularMotors

theorem solution (A d : Int) (hA : 2 ≤ A) :
    0 < (A * A) * (A + 2) + (A - 2) * (d * d) := by
  have hA2 : 0 < A * A := Int.mul_pos (by omega) (by omega)
  have h1 : 0 < (A * A) * (A + 2) := Int.mul_pos hA2 (by omega)
  have h2 : 0 ≤ (A - 2) * (d * d) := Int.mul_nonneg (by omega) (sq_nonneg d)
  omega
