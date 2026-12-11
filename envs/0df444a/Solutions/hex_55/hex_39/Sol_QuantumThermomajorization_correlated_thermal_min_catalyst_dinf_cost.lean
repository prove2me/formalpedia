-- Prove2me | solution 1 for QuantumThermomajorization.correlated_thermal_min_catalyst_dinf_cost
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:30:38.872845+00:00
-- url     : https://prove2.me/submissions/b5525f65-39a9-4196-8719-098f0dba1641

import Mathlib
theorem solution (rpn rpd rqn rqd rcn rcd : Int)
    (hrqd : 0 < rqd) (hrcd : 0 < rcd)
    (hlt : rpn * rqd < rqn * rpd)
    (hcorr : rqn * (rpd * rcd) ≤ rqd * (rpn * rcn)) :
    -- Forces r_c > 1 (rcd < rcn) whenever r_p > 0:
    0 < rpn → rcd < rcn := by
  intro hp
  by_contra h
  push_neg at h
  have h1 : rqd * (rpn * rcn) ≤ rqd * (rpn * rcd) := by
    apply mul_le_mul_of_nonneg_left _ hrqd.le
    exact mul_le_mul_of_nonneg_left h hp.le
  have h2 : rqn * rpd * rcd ≤ rqd * rpn * rcd := by nlinarith
  have h3 : rqn * rpd ≤ rqd * rpn := le_of_mul_le_mul_right h2 hrcd
  nlinarith
