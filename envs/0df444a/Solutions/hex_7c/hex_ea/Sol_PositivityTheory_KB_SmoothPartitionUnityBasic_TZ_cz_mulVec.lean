-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.cz_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:41:33.398037+00:00
-- url     : https://prove2.me/submissions/1fc50e51-52f3-467f-aac4-e2644bb27b7d

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
import Theorems.hex_c9.hex_cd.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_mz_apply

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
theorem _root_.solution (U : Matrix ι ι ℤ) (c : ι → ℤ) : cz (U *ᵥ c) = mz U *ᵥ cz c := by
  funext i
  simp [cz, mz_apply, mulVec, dotProduct]
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
