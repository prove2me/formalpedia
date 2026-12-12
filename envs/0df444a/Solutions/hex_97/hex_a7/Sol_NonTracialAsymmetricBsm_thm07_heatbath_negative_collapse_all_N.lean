-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm07_heatbath_negative_collapse_all_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:19:52.443351+00:00
-- url     : https://prove2.me/submissions/d01e7af6-4448-4139-94c1-daf02384b63e

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg
import Theorems.hex_53.hex_e4.Thm_NonTracialAsymmetricBsm_int_sq_nonneg

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (m : Int) (hm : 0 ≤ m) :
    let N := m + 3
    heatBathPoly N 1 1 < 0 ∧ 0 < heatBathPoly N 1 2 := by
  have hm2 : 0 ≤ m * m := int_sq_nonneg m
  have hm3 : 0 ≤ (m * m) * m := int_mul_nonneg hm2 hm
  have h1 : heatBathPoly (m + 3) 1 1 = -((m * m) * m + 6 * (m * m) + 9 * m + 2) := by
    unfold heatBathPoly; grind
  have h2 : heatBathPoly (m + 3) 1 2 = 8 * m + 12 := by
    unfold heatBathPoly; grind
  omega
