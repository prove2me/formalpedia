-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.mirsky_two_by_two_exact_spread
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:06:57.73688+00:00
-- url     : https://prove2.me/submissions/3a4950e8-31be-4610-ac55-0697ab28e46e

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_2a.hex_46.Thm_EigenvalueLocalizationRootGeometry_sq_nonneg_int

open EigenvalueLocalizationRootGeometry

theorem solution (a b c d : Int) :
    let F2 := 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + d) ^ 2;
    let D := (a - d) ^ 2 + 4 * b * c;
    F2 - D = 2 * (b - c) ^ 2 ∧
    D ≤ F2 ∧
    F2 - (-D) = 2 * (a - d) ^ 2 + 2 * (b + c) ^ 2 ∧
    (-D) ≤ F2 := by
  dsimp only
  have hsq1 : 0 ≤ (b - c) ^ 2 := sq_nonneg_int _
  have hsq2 : 0 ≤ (a - d) ^ 2 := sq_nonneg_int _
  have hsq3 : 0 ≤ (b + c) ^ 2 := sq_nonneg_int _
  have hid1 : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + d) ^ 2 - ((a - d) ^ 2 + 4 * b * c)
      = 2 * (b - c) ^ 2 := by grind
  have hid2 : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + d) ^ 2 - (-((a - d) ^ 2 + 4 * b * c))
      = 2 * (a - d) ^ 2 + 2 * (b + c) ^ 2 := by grind
  exact ⟨hid1, by omega, hid2, by omega⟩
