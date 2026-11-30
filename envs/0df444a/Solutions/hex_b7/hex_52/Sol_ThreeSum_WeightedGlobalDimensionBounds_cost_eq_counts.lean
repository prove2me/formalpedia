-- Prove2me | solution 1 for ThreeSum.WeightedGlobalDimensionBounds.cost_eq_counts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:48:42.452085+00:00
-- url     : https://prove2.me/submissions/7c922c2a-0888-4275-a9c6-d3d6eeacaf2a

import Definitions.hex_5a.hex_c6.Def_Submission_Weighted_GlobalParameters
import Definitions.hex_f6.hex_c9.Def_Submission_Weighted_GlobalLocalParameters
import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_fa.hex_a6.Def_Submission_Weighted_QueryBudget
import Definitions.hex_ce.hex_c4.Def_Submission_Weighted_Global_DimensionBounds
import Theorems.hex_d1.hex_d5.Thm_ThreeSum_WeightedSchedule_cacheCost_counts


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalDimensionBounds
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalBank WeightedGlobalParameters
namespace ThreeSum.WeightedGlobalDimensionBounds
theorem _root_.solution {N : ℕ} (Q : TritWord N) : cacheCost Q=512*digitCount Q 1+1025*digitCount Q 2 :=
  WeightedSchedule.cacheCost_counts Q
end ThreeSum.WeightedGlobalDimensionBounds
