-- Prove2me | solution 2 for QuantumEpidemiology.T19_bhatia_mirsky_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:25:16.054208+00:00
-- url     : https://prove2.me/submissions/6215a8ed-e74e-49d0-8504-5396ff3fc990

import Theorems.hex_9c.hex_f3.Thm_QuantumEpidemiology_T03_amgm_shielding_d2_identity

open QuantumEpidemiology

theorem solution (c : Int) :
    4 * (c * c) * (c * c) = (c * c + c * c) * (c * c + c * c) := by
  have h := T03_amgm_shielding_d2_identity (c * c) (c * c)
  rw [Int.mul_assoc]
  omega
