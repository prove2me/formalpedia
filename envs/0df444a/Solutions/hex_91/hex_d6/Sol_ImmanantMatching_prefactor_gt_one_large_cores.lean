-- Prove2me | solution 1 for ImmanantMatching.prefactor_gt_one_large_cores
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:56:39.360843+00:00
-- url     : https://prove2.me/submissions/32d467ca-1400-4dc7-959b-74d413fe5ce8

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Theorems.hex_61.hex_ef.Thm_ImmanantMatching_coreSize_double

open ImmanantMatching

theorem solution (s : Nat) (hs : s ≥ 4) :
    (coreSize s + 2) * (coreSize s + 1) > 2 * (2 * s + 1) * (coreSize s / 2 + 1) := by
  have hc := coreSize_double s
  have h2s : 2 * s < coreSize s := by
    have hsq : s * 5 ≤ s * (s + 1) := Nat.mul_le_mul_left s (by omega)
    omega
  have hdiv : 2 * (coreSize s / 2 + 1) ≤ coreSize s + 2 := by omega
  have hstep1 : 2 * (2 * s + 1) * (coreSize s / 2 + 1) ≤ (2 * s + 1) * (coreSize s + 2) := by
    calc 2 * (2 * s + 1) * (coreSize s / 2 + 1)
        = (2 * s + 1) * (2 * (coreSize s / 2 + 1)) := by grind
      _ ≤ (2 * s + 1) * (coreSize s + 2) := Nat.mul_le_mul_left (2 * s + 1) hdiv
  have hstep2 : (2 * s + 1) * (coreSize s + 2) < (coreSize s + 1) * (coreSize s + 2) := by
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hcomm : (coreSize s + 1) * (coreSize s + 2) = (coreSize s + 2) * (coreSize s + 1) := by grind
  omega
