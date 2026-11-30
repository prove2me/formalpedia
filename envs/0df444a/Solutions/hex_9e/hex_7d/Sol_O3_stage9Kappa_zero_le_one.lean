-- Prove2me | solution 1 for O3.stage9Kappa_zero_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:58.94167+00:00
-- url     : https://prove2.me/submissions/13d9e177-f480-44b5-9e33-211a153be024

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_c8.hex_41.Thm_O3_stage9Theta_pos
import Theorems.hex_4f.hex_e9.Thm_O3_stage9Theta_special_equation
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_11.hex_5e.Thm_O3_stage9Kappa_of_pos
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] O3.stage9Kappa_zero

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) :
    stage9Kappa n 0 ≤ stage9Kappa n 1 := by
  rw [stage9Kappa_zero, stage9Kappa_of_pos (by omega : 0 < (1 : ℕ))]
  have hs := stage9Theta_special_equation hn
  have ht0 := stage9Theta_pos n 0
  have ht1 := stage9Theta_pos n 1
  rw [le_div_iff₀ (by positivity : 0 < 2 * (stage9Theta n 1) ^ 2)]
  nlinarith
end O3
