-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.smd_inUJ_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:08.966517+00:00
-- url     : https://prove2.me/submissions/1f0b351e-9b24-4e51-88fa-06d60801efe5

import Mathlib
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_ef.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
open scoped ContDiff
variable {ε : Fin n → Bool}
theorem solution : inUJ ε (1 : Matrix (Fin n) (Fin n) ℂ) := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
