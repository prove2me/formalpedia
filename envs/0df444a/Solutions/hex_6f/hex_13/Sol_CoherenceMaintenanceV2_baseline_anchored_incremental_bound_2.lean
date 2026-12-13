-- Prove2me | solution 2 for CoherenceMaintenanceV2.baseline_anchored_incremental_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:38.493101+00:00
-- url     : https://prove2.me/submissions/b91602c9-a1a8-4056-847d-98e29710c0ab

import Mathlib
import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2
theorem solution
    (pMin pDiag kBT_sigma kBT_cDot kBT_sigmaDiag eps : Int)
    (hTier1 : pMin ≥ kBT_sigma)
    (hSplit : kBT_sigma = kBT_cDot + kBT_sigmaDiag)
    (hEff : pDiag ≤ kBT_sigmaDiag + eps) :
    pMin - pDiag ≥ kBT_cDot - eps := by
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
