-- Prove2me | solution 1 for ThreeSum.WeightedGlobalCoverScale.prime_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:14:52.052199+00:00
-- url     : https://prove2.me/submissions/ea8618f9-76fa-4c83-8ec5-d8650fdb7a26

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_ff.hex_e1.Def_Submission_Weighted_Global_TernaryCoverCapParameters
import Definitions.hex_1d.hex_44.Def_Submission_ThreeSum_LocalCoverBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_02.hex_45.Def_Submission_Weighted_Global_TernaryCoverScale
import Theorems.hex_b3.hex_e1.Thm_ThreeSum_WeightedGlobalCoverScale_threshold_pos
import Theorems.hex_1f.hex_ec.Thm_ThreeSum_LocalCoverBounds_selectedPrime_sq_upper


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalCoverScale
open TernaryJointType TernaryCoverLocal WeightedGlobalLocalParameters
open TernaryTypeLowerBound WeightedGlobalCoverCapParameters WeightedGlobalCoverFrequency
namespace ThreeSum.WeightedGlobalCoverScale
theorem _root_.solution (m : ℕ) : prime m^2 ≤ 16*threshold m :=
  LocalCoverBounds.selectedPrime_sq_upper (threshold_pos m)
end ThreeSum.WeightedGlobalCoverScale
