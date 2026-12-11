-- Prove2me | solution 2 for QuantumEpidemiology.T18_bhatia_mirsky_2x2_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:24:59.432928+00:00
-- url     : https://prove2.me/submissions/29a36118-dbcf-4563-a7e3-c54258aed912

import Theorems.hex_9c.hex_f3.Thm_QuantumEpidemiology_T03_amgm_shielding_d2_identity
import Theorems.hex_44.hex_0a.Thm_QuantumEpidemiology_sq_nonneg

open QuantumEpidemiology

theorem solution (c s : Int) :
    4 * (c * c) * (s * s) ≤ (c * c + s * s) * (c * c + s * s) := by
  have h := T03_amgm_shielding_d2_identity (c * c) (s * s)
  have hnn := sq_nonneg (c * c - s * s)
  rw [Int.mul_assoc]
  omega
