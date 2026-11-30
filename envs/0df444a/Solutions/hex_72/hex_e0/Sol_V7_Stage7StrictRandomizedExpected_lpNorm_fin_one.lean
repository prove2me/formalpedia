-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.lpNorm_fin_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:01.338804+00:00
-- url     : https://prove2.me/submissions/bf4362c2-6201-4ad5-ac29-ef10b6010791

import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
import Definitions.hex_3f.hex_0c.Def_V7_Proofs_Stage7StrictRandomizedExpected_Transfer
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_7f.hex_48.Thm_V7_Stage6StrictDeterministic_hardMinimizer_apply
import Theorems.hex_e8.hex_13.Thm_V7_Stage6StrictDeterministic_scalarPairingCLM_apply
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.hardMinimizer_apply
attribute [local simp] V7.Stage6StrictDeterministic.scalarPairingCLM_apply
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil



set_option autoImplicit true
open V7 V7.Stage7StrictRandomizedExpected
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution {p : ℝ} (hp : 0 < p) (x : StrictPoint) :
    lpNorm p x = |x 0| := by
  simp only [lpNorm, O3.lpNorm, O3.lpPower, Fin.sum_univ_one]
  rw [← Real.rpow_mul (abs_nonneg (x 0))]
  rw [mul_one_div_cancel hp.ne', Real.rpow_one]
end V7.Stage7StrictRandomizedExpected
