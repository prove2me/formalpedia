-- Prove2me | solution 1 for PositivityTheory.jumpWindows.LieAlgebraAction.inverse_lm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:51:35.439341+00:00
-- url     : https://prove2.me/submissions/d807730f-c1dd-4e71-b430-3f13b9e2f904

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_db.hex_66.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LieAlgebraAction
import Theorems.hex_f0.hex_e0.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_lm_inv_mul
import Theorems.hex_f7.hex_e3.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_lm_mul_inv
import Theorems.hex_58.hex_b4.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_isUnit_lm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.LieAlgebraAction
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
namespace PositivityTheory.jumpWindows.LieAlgebraAction
theorem _root_.solution {M : LieI ι a} (hM : IsUnit (Matrix.of M)) : Ring.inverse (lm M) = lm (invL M) := by
  have : (⟨lm M, lm (invL M), ContinuousLinearMap.ext fun Z => lm_mul_inv hM Z,
    ContinuousLinearMap.ext fun Z => lm_inv_mul hM Z⟩ : (LieI ι a →L[ℝ] LieI ι a)ˣ) = (isUnit_lm hM).unit :=
    Units.ext rfl
  have h2 := Ring.inverse_unit (isUnit_lm hM).unit
  rw [← this] at h2
  exact h2
end PositivityTheory.jumpWindows.LieAlgebraAction
