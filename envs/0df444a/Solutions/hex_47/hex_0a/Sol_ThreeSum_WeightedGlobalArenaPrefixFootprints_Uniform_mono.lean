-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaPrefixFootprints.Uniform.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T20:55:43.189418+00:00
-- url     : https://prove2.me/submissions/1f9465b1-88fa-4733-a696-3a29a8c6c605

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

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaPrefixFootprints
open WeightedGlobalArenaLayout WeightedGlobalArenaPairMass WeightedGlobalSignedPadding
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters WeightedGlobalNativeCompleteFrontend
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
attribute [local semireducible] Uniform

namespace ThreeSum.WeightedGlobalArenaPrefixFootprints
namespace Uniform
theorem _root_.solution {M : ℕ} {f g : ℕ→ℕ→ℕ→ℕ}
    (hg : Uniform M g) (h : ∀ n U j, j≤Nat.clog M (n^2) → f n U j≤g n U j) : Uniform M f := by
  obtain ⟨D,E,hg⟩:=hg
  exact ⟨D,E,fun n U j hj=>(h n U j hj).trans (hg n U j hj)⟩
end Uniform
end ThreeSum.WeightedGlobalArenaPrefixFootprints
