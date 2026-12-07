-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.HSt.LoweringDerivative.one_lower_left_block
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:54.453524+00:00
-- url     : https://prove2.me/submissions/8037cf11-3cb0-4f11-9593-5d11448e2db5

import Definitions.hex_cd.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LoweringDerivativeVacuum
import Definitions.hex_20.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DetSecondCayleyBlockNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.LoweringDerivative
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
theorem solution : (1 : M2 n).toBlocks₂₁ = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
