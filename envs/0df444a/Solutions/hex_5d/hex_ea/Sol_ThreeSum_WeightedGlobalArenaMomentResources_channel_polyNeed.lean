-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaMomentResources.channel_polyNeed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T16:44:40.969641+00:00
-- url     : https://prove2.me/submissions/4788f977-f32e-41f3-898b-1dea0ba27b98

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_02.hex_8c.Def_Submission_Weighted_Global_TernaryArenaPairMass
import Definitions.hex_f2.hex_18.Def_Submission_Weighted_Global_TernaryArenaReporterBounds
import Definitions.hex_cb.hex_54.Def_Submission_Weighted_Global_TernaryArenaSourceCertificate
import Definitions.hex_4e.hex_01.Def_Submission_Weighted_Global_TernaryArenaQueryModel
import Definitions.hex_62.hex_a7.Def_Submission_Weighted_Global_TernaryArenaMomentResources
import Theorems.hex_61.hex_00.Thm_ThreeSum_WeightedFrontendResources_polyNeed
import Theorems.hex_89.hex_b2.Thm_ThreeSum_WeightedGlobalArenaPairMass_envelope_powerBound
import Theorems.hex_83.hex_14.Thm_ThreeSum_WeightedGlobalFrontendResources_polyNeed
import Theorems.hex_68.hex_7e.Thm_ThreeSum_WeightedGlobalMomentChannelResources_polyNeed
import Theorems.hex_08.hex_5c.Thm_ThreeSum_WeightedGlobalMomentDetectorResources_polyNeed


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaMomentResources
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaPairMass
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters WeightedGlobalNativeMomentBounds
open WeightedGlobalMomentWeightBounds
variable {p m F r : ℕ} [Fact p.Prime]
namespace ThreeSum.WeightedGlobalArenaMomentResources
theorem _root_.solution (maps : Fin F→Weight m p) (cap M H : ℕ) :
    PolyNeed (channelNeed maps cap M H) :=
  WeightedGlobalMomentChannelResources.polyNeed (envelope_powerBound maps cap M) (2*H)
end ThreeSum.WeightedGlobalArenaMomentResources
