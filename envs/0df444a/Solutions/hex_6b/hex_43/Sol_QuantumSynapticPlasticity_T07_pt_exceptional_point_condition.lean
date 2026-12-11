-- Prove2me | solution 1 for QuantumSynapticPlasticity.T07_pt_exceptional_point_condition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:48:29.972009+00:00
-- url     : https://prove2.me/submissions/dd9628ac-b14c-40fe-ba7b-cdf004f4ff25

import Theorems.hex_7c.hex_0b.Thm_QuantumSynapticPlasticity_diff_sq
import Theorems.hex_94.hex_a5.Thm_QuantumSynapticPlasticity_mul_const_prod

open QuantumSynapticPlasticity

theorem solution (a w : Int) :
    a * a - 4 * (w * w) = (a - 2 * w) * (a + 2 * w) := by
  rw [← diff_sq a (2 * w)]
  have h : (2 * w) * (2 * w) = 4 * (w * w) := mul_const_prod 2 2 w w
  rw [h]
