-- Prove2me | solution 1 for ThreeSum.WeightedGlobalFrontendResources.rows_lt_mask
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T14:02:30.645498+00:00
-- url     : https://prove2.me/submissions/720478d4-ad60-4986-82c6-8cef36115346

import Definitions.hex_f6.hex_2a.Def_Submission_Weighted_CountFrontend
import Definitions.hex_1d.hex_8d.Def_Submission_ThreeSum_PolynomialResources
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
import Definitions.hex_f6.hex_45.Def_Submission_Weighted_Global_TernaryRadixOverhead
import Definitions.hex_31.hex_c7.Def_Submission_Weighted_Global_FrontendResources
import Theorems.hex_81.hex_43.Thm_ThreeSum_WeightedGlobalFrontendResources_rows_le_full
import Theorems.hex_3a.hex_dc.Thm_ThreeSum_LightWeightedCountFrontend_rows
attribute [local simp] ThreeSum.LightWeightedCountFrontend.rows



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalFrontendResources
open Light ThreeSum.TernaryJointType ThreeSum.WeightedGlobalBank ThreeSum.TernaryEuler
open ThreeSum.LightWeightedNearPair ThreeSum.LightWeightedQueryPlan
open ThreeSum.WeightedBankStageModel ThreeSum.LightWeightedPreparedWanted
open Filter StageBounds ThreeSum.TernaryCodeSemantics
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace ThreeSum.WeightedGlobalFrontendResources
theorem _root_.solution {N : ℕ} (hN : 0<N) (Q : TritWord N) (T : ℕ) :
    rows Q T<2^(2*N) := by
  have hpow : (3:ℕ)^N<4^N := Nat.pow_lt_pow_left (by decide) (by omega)
  have he : 2^(2*N)=4^N := by rw [pow_mul]; norm_num
  rw [he]
  exact (rows_le_full Q T).trans_lt hpow
end ThreeSum.WeightedGlobalFrontendResources
