-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.centralLogGenerating_eq_closedForm_of_mem_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:16:35.47616+00:00
-- url     : https://prove2.me/submissions/9951a0b7-46b6-4853-bd02-5cef32121d4c

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_48.hex_74.Thm_SquareMaximality_ClosedWalk_centralLogGenerating_eq_closedForm_one
import Theorems.hex_91.hex_4b.Thm_SquareMaximality_ClosedWalk_centralLogGenerating_eq_closedForm


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    centralLogGenerating t = centralLogClosedForm t := by
  rcases ht with ⟨ht0, ht1⟩
  rcases lt_or_eq_of_le ht1 with ht1 | rfl
  · apply centralLogGenerating_eq_closedForm
    rw [abs_of_nonneg ht0]
    exact ht1
  · exact centralLogGenerating_eq_closedForm_one
end SquareMaximality.ClosedWalk
