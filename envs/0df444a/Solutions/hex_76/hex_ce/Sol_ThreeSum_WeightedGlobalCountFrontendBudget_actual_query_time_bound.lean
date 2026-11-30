-- Prove2me | solution 1 for ThreeSum.WeightedGlobalCountFrontendBudget.actual_query_time_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:33:47.16298+00:00
-- url     : https://prove2.me/submissions/d7d988fe-426c-44c9-9353-405eb9223803

import Definitions.hex_30.hex_21.Def_Submission_Weighted_PreparedBudget
import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_f6.hex_2a.Def_Submission_Weighted_CountFrontend
import Definitions.hex_ff.hex_f2.Def_Submission_Weighted_Global_TernaryOversizeDimensions
import Definitions.hex_b4.hex_3f.Def_Submission_Weighted_Global_CountFrontendBudget
import Theorems.hex_d0.hex_92.Thm_ThreeSum_WeightedGlobalCountFrontendBudget_envelope_eq_new
import Theorems.hex_66.hex_5e.Thm_ThreeSum_WeightedGlobalDimensionBounds_cut_schedule
import Theorems.hex_12.hex_ca.Thm_ThreeSum_WeightedQueryBudget_actual_query_time_bound


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalCountFrontendBudget
open Filter Real Asymptotics
open TernaryJointType WeightedGlobalBank WeightedGlobalParameters WeightedGlobalDimensionBounds
open WeightedGlobalEntropyRates WeightedGlobalLocalParameters WeightedGlobalCoverScale WeightedGlobalOversizePrime WeightedGlobalOversizeRates
open WeightedGlobalCoverCapParameters
open WeightedGlobalOversizeOverhead WeightedGlobalOversizeDimensions WeightedGlobalPrincipalDimensions
open LightWeightedNearPair
open scoped Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace ThreeSum.WeightedGlobalCountFrontendBudget
theorem _root_.solution {m j L : ℕ} (Q : TritWord (fixedLength (j*m)))
    (hQ : HasType Q (fixedPi (j*m))) :
    (LightWeightedFrozenQuery.queryTime L (bankCut m j) (fixedLength (j*m)) Q : ℝ)≤
      10000*((fixedLength (j*m) : ℝ)+L+1)*((fixedLength (j*m) : ℝ)+1)*envelope m j := by
  rw [envelope_eq_new,WeightedGlobalDimensionBounds.cut_schedule]
  exact WeightedQueryBudget.actual_query_time_bound Q hQ
end ThreeSum.WeightedGlobalCountFrontendBudget
