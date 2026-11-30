-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.quad_mz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:50:22.854099+00:00
-- url     : https://prove2.me/submissions/ac4eefe2-119a-4b51-9d9f-6faa9f28a0f1

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
theorem _root_.solution (U : Matrix ι ι ℤ) (G : Matrix ι ι ℝ) (y : ι → ℝ) :
    (mz U *ᵥ y) ⬝ᵥ (G *ᵥ (mz U *ᵥ y)) = y ⬝ᵥ (((mz U)ᵀ * G * mz U) *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y (mz U)ᵀ, vecMul_transpose]
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
