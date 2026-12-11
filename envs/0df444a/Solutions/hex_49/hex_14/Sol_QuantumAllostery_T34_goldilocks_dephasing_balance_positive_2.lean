-- Prove2me | solution 2 for QuantumAllostery.T34_goldilocks_dephasing_balance_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:21:27.312191+00:00
-- url     : https://prove2.me/submissions/5c0fdc91-682d-496e-9c3a-39792f7180f9

import Theorems.hex_50.hex_8a.Thm_QuantumAllostery_mul_pos_int

open QuantumAllostery

theorem solution (K Om : Int) (hK : 2 ≤ K) (hOm : 0 < Om) :
    0 < 2 * (K - 1) * (Om * Om) := by
  have h1 : 0 < K - 1 := by omega
  have h2 : 0 < Om * Om := mul_pos_int hOm hOm
  have h3 : 0 < (K - 1) * (Om * Om) := mul_pos_int h1 h2
  have h4 : 2 * (K - 1) * (Om * Om) = 2 * ((K - 1) * (Om * Om)) := by ac_rfl
  rw [h4]
  omega
