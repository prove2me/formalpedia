-- Prove2me | solution 1 for PositivityTheory.jumpWindows.UnitChartOperator.integrable_of_rap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:32:55.989186+00:00
-- url     : https://prove2.me/submissions/035fb4b1-1300-4c94-90c4-3b830c09549e

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
open PositivityTheory.jumpWindows.UnitChartOperator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.jumpWindows.UnitChartOperator
theorem _root_.solution [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] {E : Type} [NormedAddCommGroup E] {f : V → E} (hf : Rap f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.2 (Module.finrank ℝ V + 1)
  have hi : Integrable (fun y : V => (1 + ‖y‖) ^ (-((Module.finrank ℝ V + 1 : ℕ) : ℝ))) μ :=
    integrable_one_add_norm (by push_cast; linarith)
  refine (hi.const_mul C).mono' hf.1.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hpos : 0 < (1 + ‖y‖) ^ (Module.finrank ℝ V + 1) := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hC y
end PositivityTheory.jumpWindows.UnitChartOperator
