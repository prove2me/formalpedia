-- Prove2me | solution 1 for O3.upperModelGuard_holds_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:00.651085+00:00
-- url     : https://prove2.me/submissions/ca18613f-fe12-4f83-a55b-e80f975bbe5e

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (fx fy linear stepSq M : ℝ) :
    (upperModelGuard fx fy linear stepSq M).Holds ↔
      fy ≤ fx + linear + (M / 2) * stepSq := by
  simp [GuardCheck.Holds, upperModelGuard]
end O3
