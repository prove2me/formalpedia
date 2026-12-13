-- Prove2me | solution 2 for PositivityTheory.jumpWindows.UnitChartOperator.e_crd_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:34.831085+00:00
-- url     : https://prove2.me/submissions/de9de443-8013-4655-8b9e-ca2ea15fa8e9

import Mathlib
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
theorem solution (i : Fin (Module.finrank ℝ (LieI ι a))) (Z : LieI ι a) :
    e_crd i Z = (e_b ι a).coord i Z := by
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
  | (try unfold e_crd; try unfold e_b; try unfold coord; first | rfl | simp_all | ring | omega | grind | aesop)
