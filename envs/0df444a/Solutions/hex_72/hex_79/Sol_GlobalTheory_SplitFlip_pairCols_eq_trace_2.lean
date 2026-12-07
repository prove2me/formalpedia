-- Prove2me | solution 2 for GlobalTheory.SplitFlip.pairCols_eq_trace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:17:36.043247+00:00
-- url     : https://prove2.me/submissions/d6a64f82-d3eb-4848-968d-7485a10a4ea9

import Mathlib
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type*}
variable [DecidableEq D]
variable [Fintype A]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [DecidableEq D]
theorem solution (P : Finset D) (Y : Matrix A D k) (T : Matrix A P k) :
    pairCols P Y T = trace (T * (Y.submatrix id (Subtype.val : P → D))ᵀ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
