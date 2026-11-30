-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.hardValue_minimum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:26.615443+00:00
-- url     : https://prove2.me/submissions/19073f07-cf46-4d09-a76b-f130a9dc2271

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Theorems.hex_08.hex_14.Thm_V7_Stage6StrictDeterministic_hardValue_of_le
import Theorems.hex_2a.hex_5f.Thm_V7_Stage6StrictDeterministic_hardValue_of_middle
import Theorems.hex_70.hex_c9.Thm_V7_Stage6StrictDeterministic_hardValue_of_right
import Theorems.hex_d8.hex_40.Thm_V7_Stage6StrictDeterministic_hardValue_at_minimizer

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H : ℝ} (heps : 0 < eps) (hH : 0 < H)
    (z : ℝ) : hardValue eps H (2 * H) ≤ hardValue eps H z := by
  rw [hardValue_at_minimizer hH]
  by_cases hzH : z ≤ H
  · rw [hardValue_of_le hzH]
    nlinarith
  · have hHz : H < z := lt_of_not_ge hzH
    by_cases hz3 : z ≤ 3 * H
    · rw [hardValue_of_middle hHz hz3]
      have hcoef : 0 ≤ eps / H := (div_pos heps hH).le
      have hsquare : 0 ≤ (z - 2 * H) ^ 2 := sq_nonneg _
      have hidentity :
          -(2 * eps) * z + ((2 * eps) / (2 * H)) * (z - H) ^ 2 +
              3 * eps * H = (eps / H) * (z - 2 * H) ^ 2 := by
        field_simp [ne_of_gt hH]
        ring
      nlinarith [mul_nonneg hcoef hsquare]
    · rw [hardValue_of_right hH.le (lt_of_not_ge hz3)]
      nlinarith
end V7.Stage6StrictDeterministic
