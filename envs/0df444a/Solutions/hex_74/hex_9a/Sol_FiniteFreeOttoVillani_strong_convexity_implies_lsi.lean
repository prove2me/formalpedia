-- Prove2me | solution 1 for FiniteFreeOttoVillani.strong_convexity_implies_lsi
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:57:47.930365+00:00
-- url     : https://prove2.me/submissions/8fd57068-e8d8-45da-89f8-f1b15a2d7ba4

import Theorems.hex_50.hex_2d.Thm_FiniteFreeOttoVillani_sq_nonneg
import Theorems.hex_38.hex_59.Thm_FiniteFreeOttoVillani_strong_convexity_lsi_identity

open FiniteFreeOttoVillani

theorem solution (kappa dF g w : Int)
    (hk : 0 ≤ kappa)
    (hconv : 2 * dF ≤ 2 * g * w - kappa * (w * w)) :
    2 * kappa * dF ≤ g * g := by
  have hmul : kappa * (2 * dF) ≤ kappa * (2 * g * w - kappa * (w * w)) :=
    Int.mul_le_mul_of_nonneg_left hconv hk
  have hid := strong_convexity_lsi_identity kappa g w
  have hsq := sq_nonneg (kappa * w - g)
  have hcomm : kappa * (2 * dF) = 2 * kappa * dF := by
    rw [← Int.mul_assoc kappa 2 dF, Int.mul_comm kappa 2]
  rw [hcomm] at hmul
  omega
