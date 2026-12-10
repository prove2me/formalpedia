-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.remote_wigner_thermal_heralding_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:26:56.845597+00:00
-- url     : https://prove2.me/submissions/a97d5f69-c718-471c-9688-94d76ad5914b

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (k eN eD tN tD pN pD : Int) :
    -- (i) Pure heralding (eps = 0): A - 2*eta < 0  <->  eN * (2*tD + 2*tN) > eD * (tD + 2*tN)
    ((eD * tD + 2 * (eD - eN) * tN - 2 * eN * tD < 0 ↔
      eD * (tD + 2 * tN) < eN * (2 * tD + 2 * tN)) ∧
    -- (ii) Tight-frame saturation eta = k/(2k-1):
    --      (2k-1)*tD*pD + 2*(k-1)*tN*pD - 2*k*tD*(pD - pN) < 0
    --      <-> 2*k*pN*tD + 2*(k-1)*tN*pD < tD*pD
    ((2 * k - 1) * tD * pD + 2 * (k - 1) * tN * pD - 2 * k * tD * (pD - pN) < 0 ↔
      2 * k * pN * tD + 2 * (k - 1) * tN * pD < tD * pD)) := by
  constructor
  · have h1 : eD * tD + 2 * (eD - eN) * tN - 2 * eN * tD
            = eD * (tD + 2 * tN) - eN * (2 * tD + 2 * tN) := by
      have ha : 2 * (eD - eN) * tN = 2 * eD * tN - 2 * eN * tN := by
        rw [Int.mul_sub, Int.sub_mul]
      have hb : eD * (tD + 2 * tN) = eD * tD + 2 * eD * tN := by
        rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm eD 2]
      have hc : eN * (2 * tD + 2 * tN) = 2 * eN * tD + 2 * eN * tN := by
        rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm eN 2, ← Int.mul_assoc, Int.mul_comm eN 2]
      rw [ha, hb, hc]; omega
    rw [h1]; omega
  · have h2 : (2 * k - 1) * tD * pD + 2 * (k - 1) * tN * pD - 2 * k * tD * (pD - pN)
            = 2 * k * pN * tD + 2 * (k - 1) * tN * pD - tD * pD := by
      have ha : (2 * k - 1) * tD * pD = 2 * k * tD * pD - tD * pD := by
        rw [Int.sub_mul, Int.one_mul, Int.sub_mul]
      have hb : 2 * k * tD * (pD - pN) = 2 * k * tD * pD - 2 * k * pN * tD := by
        rw [Int.mul_sub, Int.mul_assoc (2 * k) tD pN, Int.mul_comm tD pN, ← Int.mul_assoc]
      rw [ha, hb]; omega
    rw [h2]; omega
