-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.displacement_le_traceDisplacementBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:56:57.361885+00:00
-- url     : https://prove2.me/submissions/d7bee195-cd2d-4b8f-837d-99e8a62ee0a4

import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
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


attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (x0 : StrictPoint)
    {trace : StrictTranscript} {obs : StrictObservation} (hobs : obs ∈ trace) :
    obs.point 0 - x0 0 ≤ traceDisplacementBound x0 trace := by
  induction trace with
  | nil => simp at hobs
  | cons head tail ih =>
      simp only [List.mem_cons] at hobs
      rcases hobs with rfl | hobs
      · exact le_max_left _ _
      · exact (ih hobs).trans (le_max_right _ _)
end V7.Stage6StrictDeterministic
