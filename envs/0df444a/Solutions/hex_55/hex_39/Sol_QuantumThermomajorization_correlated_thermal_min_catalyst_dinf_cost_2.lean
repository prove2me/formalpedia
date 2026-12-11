-- Prove2me | solution 2 for QuantumThermomajorization.correlated_thermal_min_catalyst_dinf_cost
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:31:32.663776+00:00
-- url     : https://prove2.me/submissions/d324577d-9c8a-4e41-8fab-38100d29cc09

import Theorems.hex_58.hex_cf.Thm_QuantumThermomajorization_mul_pos_int

open QuantumThermomajorization

theorem solution (rpn rpd rqn rqd rcn rcd : Int)
    (hrqd : 0 < rqd) (hrcd : 0 < rcd)
    (hlt : rpn * rqd < rqn * rpd)
    (hcorr : rqn * (rpd * rcd) ≤ rqd * (rpn * rcn)) :
    -- Forces r_c > 1 (rcd < rcn) whenever r_p > 0:
    0 < rpn → rcd < rcn := by
  intro hrpn
  by_cases hgt : rcd < rcn
  · exact hgt
  · have h1 : rpn * rcn ≤ rpn * rcd := by
      have : 0 ≤ rpn * (rcd - rcn) := Int.mul_nonneg (by omega) (by omega)
      have hrew : rpn * rcd - rpn * rcn = rpn * (rcd - rcn) := by grind
      omega
    have h2 : rqd * (rpn * rcn) ≤ rqd * (rpn * rcd) := by
      have : 0 ≤ rqd * (rpn * rcd - rpn * rcn) := Int.mul_nonneg (by omega) (by omega)
      have hrew : rqd * (rpn * rcd) - rqd * (rpn * rcn) = rqd * (rpn * rcd - rpn * rcn) := by grind
      omega
    have h3 : rqd * (rpn * rcd) < rqn * (rpd * rcd) := by
      have : 0 < rcd * (rqn * rpd - rpn * rqd) := mul_pos_int hrcd (by omega)
      have hrew : rqn * (rpd * rcd) - rqd * (rpn * rcd) = rcd * (rqn * rpd - rpn * rqd) := by grind
      omega
    omega
