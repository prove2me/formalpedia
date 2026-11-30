-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.hardValue_eq_minimizer_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:01.183753+00:00
-- url     : https://prove2.me/submissions/a9dfbcb8-299f-49f9-84da-4ee8b060d55c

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
    (z : ℝ) : hardValue eps H z = hardValue eps H (2 * H) ↔ z = 2 * H := by
  constructor
  · intro heq
    rw [hardValue_at_minimizer hH] at heq
    by_cases hzH : z ≤ H
    · rw [hardValue_of_le hzH] at heq
      nlinarith
    · have hHz : H < z := lt_of_not_ge hzH
      by_cases hz3 : z ≤ 3 * H
      · rw [hardValue_of_middle hHz hz3] at heq
        have hidentity :
            -(2 * eps) * z + ((2 * eps) / (2 * H)) * (z - H) ^ 2 +
                3 * eps * H = (eps / H) * (z - 2 * H) ^ 2 := by
          field_simp [ne_of_gt hH]
          ring
        have hprod : (eps / H) * (z - 2 * H) ^ 2 = 0 := by
          linarith
        rcases mul_eq_zero.mp hprod with hcoef | hsquare
        · exact False.elim ((div_ne_zero (ne_of_gt heps) (ne_of_gt hH)) hcoef)
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsquare)
      · rw [hardValue_of_right hH.le (lt_of_not_ge hz3)] at heq
        nlinarith
  · rintro rfl
    rfl
end V7.Stage6StrictDeterministic
