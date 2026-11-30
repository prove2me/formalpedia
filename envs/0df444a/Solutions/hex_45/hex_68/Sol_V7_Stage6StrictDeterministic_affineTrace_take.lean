-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.affineTrace_take
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:54:35.985858+00:00
-- url     : https://prove2.me/submissions/2abf175f-0c91-465d-bf4c-b8db20947b4d

import Definitions.hex_a8.hex_62.Def_V7_StrictStatements
import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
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
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (method : StrictLocalMethod) (eps : ℝ)
    {m n : ℕ} (hmn : m ≤ n) :
    (affineTrace method eps n).take m = affineTrace method eps m := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst m
      rfl
  | succ n ih =>
      by_cases hmn' : m ≤ n
      · rw [affineTrace_succ, List.take_append_of_le_length]
        · exact ih hmn'
        · simpa using hmn'
      · have hm : m = n + 1 := by omega
        subst m
        simp [affineTrace_succ]
end V7.Stage6StrictDeterministic
