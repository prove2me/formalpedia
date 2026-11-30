-- Prove2me | solution 1 for GlobalTheory.T.gram_det_option_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:24:46.092211+00:00
-- url     : https://prove2.me/submissions/d0880186-4595-4096-b4de-207181060e04

import Mathlib
import Definitions.hex_e2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramDetOptionFormula
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_29.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramDetOptionFormulaStatement
import Theorems.hex_28.hex_42.Thm_GlobalTheory_gram_det_option_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (w0 : A0 k) (y : ι → A0 k) (κ t : ι → ℝ), (∀ i, ⟪y i, w0⟫_ℝ = 0) →
  (Matrix.gram ℝ (fun o : Option ι => o.elim w0 fun i => κ i • y i + t i • w0)).det =
    ‖w0‖ ^ 2 * (∏ i, κ i ^ 2) * (Matrix.gram ℝ y).det := by
  first | exact @GlobalTheory.gram_det_option_orth | exact GlobalTheory.gram_det_option_orth | (intros; apply GlobalTheory.gram_det_option_orth <;> assumption)
end _root_.GlobalTheory.T
