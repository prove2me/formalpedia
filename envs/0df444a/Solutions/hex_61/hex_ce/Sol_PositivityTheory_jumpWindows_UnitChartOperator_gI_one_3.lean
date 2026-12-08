-- Prove2me | solution 3 for PositivityTheory.jumpWindows.UnitChartOperator.gI_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:20.752887+00:00
-- url     : https://prove2.me/submissions/e7e85070-922a-49cc-9d82-ac4e1b5a4c78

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
variable {ι : Type} [Fintype ι] {a : ℕ}
theorem solution : gI (1 : GL (Fin a) (ι → ℂ)) = oneI ι a := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold oneI; first | rfl | simp_all | ring | omega | grind | aesop)
