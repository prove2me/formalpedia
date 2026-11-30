-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaPrefixFootprints.alphabet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T20:57:43.192914+00:00
-- url     : https://prove2.me/submissions/b2365225-9a6c-4e95-b8e7-0f0cff6be798

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_02.hex_8c.Def_Submission_Weighted_Global_TernaryArenaPairMass
import Definitions.hex_69.hex_31.Def_Submission_Weighted_Global_LightTernaryDimensionsBudget
import Definitions.hex_38.hex_e1.Def_Submission_ThreeSum_LightTernaryInitialBudgets
import Definitions.hex_7d.hex_8d.Def_Submission_Weighted_Global_TernaryMomentWeightBounds
import Definitions.hex_51.hex_d3.Def_Submission_Weighted_Global_TernaryArenaCapacity
import Definitions.hex_71.hex_b6.Def_Submission_ThreeSum_LightTernaryPairedPotential
import Definitions.hex_c5.hex_c7.Def_Submission_Weighted_Global_TernaryMomentChannelResources
import Definitions.hex_32.hex_d4.Def_Submission_ThreeSum_LightTernaryAppendKeys
import Definitions.hex_a5.hex_a5.Def_Submission_Weighted_Global_TernaryArenaPrefixFootprints
import Theorems.hex_e0.hex_3d.Thm_ThreeSum_WeightedGlobalArenaPairMass_fixed_pow_clog


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaPrefixFootprints
open WeightedGlobalArenaLayout WeightedGlobalArenaPairMass WeightedGlobalSignedPadding
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters WeightedGlobalNativeCompleteFrontend
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
attribute [local semireducible] Uniform

namespace ThreeSum.WeightedGlobalArenaPrefixFootprints
theorem _root_.solution {M : ℕ} (hM : 1<M) (A : ℕ) : Uniform M (fun _ _ j=>A^j) := by
  refine ⟨M^(A+1),2*(A+1),fun n U j hj=>?_⟩
  have hh := (Nat.pow_le_pow_left (Nat.le_succ A) j).trans
    ((Nat.pow_le_pow_right (by omega : 1≤A+1) hj).trans (fixed_pow_clog M (A+1) n hM))
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : n+1≤n+U+1) _))
end ThreeSum.WeightedGlobalArenaPrefixFootprints
