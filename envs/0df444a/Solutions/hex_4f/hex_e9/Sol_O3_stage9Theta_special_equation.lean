-- Prove2me | solution 1 for O3.stage9Theta_special_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:37:24.559799+00:00
-- url     : https://prove2.me/submissions/a978a697-972b-48b7-be22-02ca40491d2c

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_f1.hex_60.Thm_O3_stage9Theta_of_pos
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_9b.hex_26.Thm_O3_thetaZeroStep_equation
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] O3.stage9Theta_zero

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {n : ℕ} (_hn : 1 ≤ n) :
    (stage9Theta n 0) ^ 2 - stage9Theta n 0 =
      2 * (stage9Theta n 1) ^ 2 := by
  rw [stage9Theta_zero, ogmgThetaZero,
    stage9Theta_of_pos (by omega : 0 < (1 : ℕ))]
  have hsub : n - 1 = n - 1 := rfl
  exact thetaZeroStep_equation _
end O3
