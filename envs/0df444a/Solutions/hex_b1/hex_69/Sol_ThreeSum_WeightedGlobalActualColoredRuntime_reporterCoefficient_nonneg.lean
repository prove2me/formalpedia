-- Prove2me | solution 1 for ThreeSum.WeightedGlobalActualColoredRuntime.reporterCoefficient_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T23:47:29.199854+00:00
-- url     : https://prove2.me/submissions/751a28ef-0850-49c7-84f6-960f43293f04

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_e7.hex_6c.Def_Submission_Weighted_Global_TernaryActualRuntimeParameters
import Definitions.hex_d7.hex_c2.Def_Submission_Weighted_Global_LightTernaryColorPreparationProof
import Definitions.hex_e1.hex_2b.Def_Submission_Weighted_Global_LightTernaryPreparedPostSelection
import Definitions.hex_00.hex_49.Def_Submission_Weighted_Global_TernaryFastProgramBudget
import Definitions.hex_a5.hex_e0.Def_Submission_Weighted_Global_TernaryActualCleanupRuntime
import Definitions.hex_dc.hex_6f.Def_Submission_Weighted_Global_TernaryActualColoredRuntime
import Theorems.hex_99.hex_70.Thm_ThreeSum_WeightedGlobalActualPrefixRuntime_hostConstant_nonneg
import Theorems.hex_e7.hex_6d.Thm_ThreeSum_WeightedGlobalActualSeedRuntime_volumeConstant_nonneg


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalActualColoredRuntime
open Light Real Filter StageBounds ArithmeticStageBounds
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalNativeCompleteFrontend
open WeightedGlobalActualPrefixRuntime WeightedGlobalActualSeedRuntime WeightedGlobalEntropyRates
open WeightedGlobalOversizePrime WeightedGlobalOversizeRates WeightedGlobalOversizeOverhead WeightedGlobalCoverScale
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
attribute [local instance] Classical.propDecidable
namespace ThreeSum.WeightedGlobalActualColoredRuntime
theorem _root_.solution (K k c d m F D E κ B H : ℕ) :
    0≤reporterCoefficient K k c d m F D E κ B H:=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hostConstant_nonneg _ _ _ _ _ _ _ _ _)
    (mul_nonneg (by norm_num) (volumeConstant_nonneg _ _ _ _ _)))
end ThreeSum.WeightedGlobalActualColoredRuntime
