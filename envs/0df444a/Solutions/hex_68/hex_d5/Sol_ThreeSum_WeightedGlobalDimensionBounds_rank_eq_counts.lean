-- Prove2me | solution 1 for ThreeSum.WeightedGlobalDimensionBounds.rank_eq_counts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:48:45.291977+00:00
-- url     : https://prove2.me/submissions/4d75a297-a0ad-4508-92da-600fbb8452f3

import Definitions.hex_5a.hex_c6.Def_Submission_Weighted_GlobalParameters
import Definitions.hex_f6.hex_c9.Def_Submission_Weighted_GlobalLocalParameters
import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_fa.hex_a6.Def_Submission_Weighted_QueryBudget
import Definitions.hex_ce.hex_c4.Def_Submission_Weighted_Global_DimensionBounds
import Theorems.hex_6a.hex_db.Thm_ThreeSum_WeightedSchedule_rank_counts


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalDimensionBounds
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalBank WeightedGlobalParameters
namespace ThreeSum.WeightedGlobalDimensionBounds
theorem _root_.solution {N : ℕ} (Q : TritWord N) : rank Q=digitCount Q 1+2*digitCount Q 2 :=
  WeightedSchedule.rank_counts Q
end ThreeSum.WeightedGlobalDimensionBounds
