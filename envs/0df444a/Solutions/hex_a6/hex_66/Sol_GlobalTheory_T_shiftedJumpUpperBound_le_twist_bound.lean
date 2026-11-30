-- Prove2me | solution 1 for GlobalTheory.T.shiftedJumpUpperBound_le_twist_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:15:31.846737+00:00
-- url     : https://prove2.me/submissions/6d6386b1-45c6-40d7-a253-6d3f758f8419

import Mathlib
import Definitions.hex_da.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ShiftedJumpUpperBoundLeTwistBound
import Mathlib
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_39.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemIntPts
import Definitions.hex_7d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ShiftedJumpUpperBoundLeTwistBoundStatement
import Theorems.hex_29.hex_13.Thm_GlobalTheory_hS_le_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (t : ℕ) (up : Bool) (Fl Fc : Finset ℤ) (η S B W0 : ℝ), 1 ≤ t → (t : ℝ) ≤ η → 0 ≤ B → 0 ≤ S →
    (∀ z ∈ Fl, |(z : ℝ) - ((t : ℝ) - 1) / 2| ≤ η ∧ 2 * B + (t : ℝ) / 2 + 3 ≤ |(z : ℝ) - ((t : ℝ) - 1) / 2|) →
    (∀ z ∈ Fc, W0 ≤ (if up then (z : ℝ) - ((t : ℝ) - 1) / 2 else ((t : ℝ) - 1) / 2 - z) ∧
      (if up then (z : ℝ) - ((t : ℝ) - 1) / 2 else ((t : ℝ) - 1) / 2 - z) ≤ W0 + S + η + 1) →
    2 * B + (t : ℝ) / 2 + 3 ≤ W0 →
    ((GlobalTheory.PositionData.hS up t Fl Fc : ℕ) : ℝ) ≤ W0 + S + 2 * η + 3 := by
  first | exact @GlobalTheory.hS_le_bound | exact GlobalTheory.hS_le_bound | (intros; apply GlobalTheory.hS_le_bound <;> assumption)
end _root_.GlobalTheory.T
