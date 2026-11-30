-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.traceDisplacementBound_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:37.06017+00:00
-- url     : https://prove2.me/submissions/fde3b20e-f421-4d0d-bcf7-d2af168d22c8

import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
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
open MeasureTheory Filter
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution (x0 : StrictPoint)
    (trace : StrictTranscript) {H : ℝ} (hH : 0 < H) :
    traceDisplacementBound x0 trace < H ↔
      ∀ obs ∈ trace, obs.point 0 - x0 0 < H := by
  induction trace with
  | nil => simp [hH]
  | cons head tail ih =>
      simp only [traceDisplacementBound_cons, max_lt_iff, ih, List.mem_cons]
      constructor
      · rintro ⟨hhead, htail⟩ obs (rfl | hobs)
        · exact hhead
        · exact htail obs hobs
      · intro h
        exact ⟨h head (by simp), fun obs hobs => h obs (by simp [hobs])⟩
end V7.Stage7StrictRandomizedExpected
