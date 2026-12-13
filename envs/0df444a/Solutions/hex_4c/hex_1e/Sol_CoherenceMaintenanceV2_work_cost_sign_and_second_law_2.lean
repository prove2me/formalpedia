-- Prove2me | solution 2 for CoherenceMaintenanceV2.work_cost_sign_and_second_law
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:51.378743+00:00
-- url     : https://prove2.me/submissions/e8c3b9b1-ea91-49b6-8eea-df76ee777525

import Mathlib
import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2
theorem solution
    (sS sW sS' sB' sW' iMulti : Int)
    (hInv : sS' + sB' + sW' + iMulti = sS + sW)
    (hB : sB' ≥ 0)
    (hI : iMulti ≥ 0) :
    (sW - sW') ≥ (sS' - sS) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
