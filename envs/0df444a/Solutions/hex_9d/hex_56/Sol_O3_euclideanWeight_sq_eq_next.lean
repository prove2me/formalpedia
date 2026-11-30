-- Prove2me | solution 1 for O3.euclideanWeight_sq_eq_next
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:38:49.655808+00:00
-- url     : https://prove2.me/submissions/8c244fb3-dacd-4a16-8b64-b8148c0998a9

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_1f.hex_70.Thm_O3_euclideanA_nonneg
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_47.hex_4f.Thm_O3_euclideanWeight_equation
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


attribute [local simp] O3.euclideanA_succ

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (k : ℕ) :
    (euclideanWeight (euclideanA k)) ^ 2 = euclideanA (k + 1) := by
  rw [euclideanA_succ]
  exact euclideanWeight_equation (euclideanA_nonneg k)
end O3
