-- Prove2me | solution 3 for PositivityTheory.Rg.Sw.WR.T.continuous_herm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:43:14.97223+00:00
-- url     : https://prove2.me/submissions/7c5dfdb1-3f42-4272-9295-bc23dc12dcb8

import Mathlib
import Definitions.hex_1b.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_DifferentiableOfTop
import Definitions.hex_35.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ContinuousHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.T
open PositivityTheory.Rg.Sw
variable {n : ℕ}
theorem solution : Continuous (herm : E n → Matrix (Fin n) (Fin n) ℂ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
