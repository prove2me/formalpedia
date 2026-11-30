-- Prove2me | solution 1 for PositivityTheory.jumpWindows.UnitChartOperator.e_crd_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:37:22.274553+00:00
-- url     : https://prove2.me/submissions/cc2311c4-9cfb-4c6a-b2e1-0346a5815a8e

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator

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
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
namespace PositivityTheory.jumpWindows.UnitChartOperator
theorem _root_.solution (i : Fin (Module.finrank ℝ (LieI ι a))) (Z : LieI ι a) :
    e_crd i Z = (e_b ι a).coord i Z := rfl
end PositivityTheory.jumpWindows.UnitChartOperator
