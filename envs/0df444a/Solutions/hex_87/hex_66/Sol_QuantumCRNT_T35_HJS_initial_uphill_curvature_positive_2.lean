-- Prove2me | solution 2 for QuantumCRNT.T35_HJS_initial_uphill_curvature_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:42:31.678773+00:00
-- url     : https://prove2.me/submissions/01f811cd-a3c1-462e-9f1d-46c6250c26a0

import Theorems.hex_a3.hex_e2.Thm_QuantumCRNT_mul_pos_int
import Theorems.hex_5b.hex_34.Thm_QuantumCRNT_sq_pos_of_ne_zero

open QuantumCRNT

theorem solution (Om r0 : Int) (hOm : Om ≠ 0) (hr0 : r0 ≠ 0) :
    0 < 4 * (Om * Om) * (r0 * r0) := by
  have h1 : 0 < Om * Om := sq_pos_of_ne_zero Om hOm
  have h2 : 0 < r0 * r0 := sq_pos_of_ne_zero r0 hr0
  have h3 : 0 < (Om * Om) * (r0 * r0) := mul_pos_int h1 h2
  have h4 : 4 * (Om * Om) * (r0 * r0) = 4 * ((Om * Om) * (r0 * r0)) := by ac_rfl
  rw [h4]
  omega
