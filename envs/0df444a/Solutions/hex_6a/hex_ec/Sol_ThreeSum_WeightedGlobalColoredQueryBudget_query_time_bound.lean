-- Prove2me | solution 1 for ThreeSum.WeightedGlobalColoredQueryBudget.query_time_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T02:15:29.194481+00:00
-- url     : https://prove2.me/submissions/d6b8f336-97dd-4fea-8a60-3cea1e4cfc06

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_89.hex_f4.Def_Submission_Weighted_Global_TernaryUniformQueryTime
import Definitions.hex_c4.hex_e9.Def_Submission_Weighted_Global_TernaryColoredLoopSetup
import Definitions.hex_2f.hex_1b.Def_Submission_Weighted_Global_TernaryColoredQueryBudget
import Theorems.hex_0c.hex_10.Thm_ThreeSum_WeightedGlobalArenaScoreScan_KeepInputs_trans
import Theorems.hex_40.hex_2f.Thm_ThreeSum_WeightedGlobalCountFrontendBudget_envelope_pos
import Theorems.hex_e7.hex_c1.Thm_ThreeSum_WeightedGlobalUniformQueryTime_allocated_word
import Theorems.hex_ed.hex_e5.Thm_ThreeSum_WeightedGlobalUniformQueryTime_maximum_bound
import Theorems.hex_9f.hex_d3.Thm_ThreeSum_WeightedQueryBudget_envelope_pos


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalColoredQueryBudget
open WeightedGlobalConcreteProfile WeightedGlobalColoredLoopSetup WeightedGlobalArenaSourceSetup
open WeightedGlobalLocalParameters
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
variable {κ : ℕ}
namespace ThreeSum.WeightedGlobalColoredQueryBudget
theorem _root_.solution (P : Profile κ) (n free : ℕ) (A B C : List ℤ)
    (hn : 1<n) (hA : A.length≤n) (hB : B.length≤n) (hC : C.length≤n) :
    (queryTime P n free A B C:ℝ)≤
      (coefficient P:ℝ)*(J P n+1:ℕ)^3*
        WeightedGlobalCountFrontendBudget.envelope P.m (rounds P n) := by
  have hword : ∀j≤WeightedGlobalCoverScale.radixLength P.m n,
      WeightedGlobalFrontendResources.eulerBound (N P.m j)
        (valueCap (r:=j) P.maps P.cap (baseInput P n free A B C))≤
      (256*(P.allocation.D+1))*(n+n^κ+1)^P.allocation.E := by
    intro j hj
    exact WeightedGlobalUniformQueryTime.allocated_word P.maps P.allocation (baseInput P n free A B C)
      hj hB hC (Nat.mul_le_mul_right _ hA) (le_refl _)
  have hh := WeightedGlobalUniformQueryTime.maximum_bound P.maps P.cap (baseInput P n free A B C)
    P.blockPositive hn (le_refl (n^κ)) hword
  change (queryTime P n free A B C:ℝ)≤
    (coefficient P:ℝ)*(WeightedGlobalCoverScale.radixLength P.m n+1:ℕ)^3*
      WeightedGlobalCountFrontendBudget.envelope P.m (rounds P n) at hh
  apply hh.trans
  have hr : WeightedGlobalCoverScale.radixLength P.m n≤J P n := by
    unfold J LightWeightedGlobalDimensions.J WeightedGlobalSignedPadding.paddedLength LightWeightedGlobalDimensions.r Profile.M
    unfold WeightedGlobalCoverScale.radixLength
    omega
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_le_pow_left (Nat.add_le_add_right hr 1) 3)
      (Nat.cast_nonneg _)) (WeightedGlobalCountFrontendBudget.envelope_pos _ _).le
end ThreeSum.WeightedGlobalColoredQueryBudget
