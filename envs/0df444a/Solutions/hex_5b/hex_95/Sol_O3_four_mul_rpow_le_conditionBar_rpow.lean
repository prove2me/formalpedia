-- Prove2me | solution 1 for O3.four_mul_rpow_le_conditionBar_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:52:02.296681+00:00
-- url     : https://prove2.me/submissions/084ae19c-1399-401b-b262-778e037a0f13

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
import Theorems.hex_10.hex_4e.Thm_O3_condition_nonneg
import Theorems.hex_d9.hex_42.Thm_O3_condition_rpow_le_conditionBar_rpow

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (P : AdmissibleInstance d p)
    {a : ℝ} (ha : 0 ≤ a) :
    (4 * P.condition) ^ a ≤ 4 ^ a * P.conditionBar ^ a := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (condition_nonneg P)]
  exact mul_le_mul_of_nonneg_left (condition_rpow_le_conditionBar_rpow P ha)
    (Real.rpow_nonneg (by norm_num) _)
end O3
