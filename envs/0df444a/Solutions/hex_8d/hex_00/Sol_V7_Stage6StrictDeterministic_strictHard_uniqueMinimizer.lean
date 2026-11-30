-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.strictHard_uniqueMinimizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:52.820528+00:00
-- url     : https://prove2.me/submissions/b91c0467-874d-4d7c-8968-63af59a47679

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
import Theorems.hex_48.hex_f0.Thm_V7_Stage6StrictDeterministic_strictPoint_ext
import Theorems.hex_7f.hex_48.Thm_V7_Stage6StrictDeterministic_hardMinimizer_apply
import Theorems.hex_e8.hex_16.Thm_V7_Stage6StrictDeterministic_strictHardFamily_eq_hardValue
import Theorems.hex_e8.hex_13.Thm_V7_Stage6StrictDeterministic_scalarPairingCLM_apply
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_9e.hex_e9.Thm_V7_Stage6StrictDeterministic_hardValue_eq_minimizer_iff
import Theorems.hex_8c.hex_d4.Thm_V7_Stage6StrictDeterministic_hardValue_minimum
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil


attribute [local simp] V7.Stage6StrictDeterministic.hardMinimizer_apply
attribute [local simp] V7.Stage6StrictDeterministic.scalarPairingCLM_apply

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H : ℝ} (x0 : StrictPoint)
    (heps : 0 < eps) (hH : 0 < H) :
    UniqueMinimizer (strictHardFamily eps x0 H) (hardMinimizer x0 H) := by
  constructor
  · intro x
    rw [strictHardFamily_eq_hardValue, strictHardFamily_eq_hardValue]
    have hzstar : hardMinimizer x0 H 0 - x0 0 = 2 * H := by
      simp [hardMinimizer]
    rw [hzstar]
    exact hardValue_minimum heps hH (x 0 - x0 0)
  · intro x heq
    rw [strictHardFamily_eq_hardValue, strictHardFamily_eq_hardValue] at heq
    have hscalar : hardValue eps H (x 0 - x0 0) = hardValue eps H (2 * H) := by
      simpa [hardMinimizer] using heq
    have hz := (hardValue_eq_minimizer_iff heps hH (x 0 - x0 0)).mp hscalar
    apply strictPoint_ext
    simp [hardMinimizer]
    linarith
end V7.Stage6StrictDeterministic
