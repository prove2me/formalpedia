-- Prove2me | solution 1 for ThreeSum.WeightedGlobalOversizeOverhead.selectedMoment_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:04:15.24524+00:00
-- url     : https://prove2.me/submissions/a2595548-0ec2-4bef-b8d3-136268ddec05

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_fb.hex_e2.Def_Submission_Weighted_Global_TernaryOversizeRates
import Definitions.hex_f6.hex_45.Def_Submission_Weighted_Global_TernaryRadixOverhead
import Definitions.hex_cf.hex_cc.Def_Submission_Weighted_Global_TernaryOversizeOverhead

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalOversizeOverhead
open Filter Real WeightedGlobalParameters WeightedGlobalEntropyRates WeightedGlobalCoverScale
open WeightedGlobalLocalParameters TernaryCoverLocal WeightedGlobalOversizePrime WeightedGlobalOversizeRates
open WeightedGlobalCoverFrequency WeightedGlobalCoverCapParameters
open scoped Topology
set_option maxHeartbeats 1000000
namespace ThreeSum.WeightedGlobalOversizeOverhead
theorem _root_.solution {K : ℕ} (hK : 0 < K) : 0 < selectedMoment K := by
  unfold selectedMoment
  positivity
end ThreeSum.WeightedGlobalOversizeOverhead
