-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_Pb_Lat___dpA_837ee9b15a2f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:45.220915+00:00
-- url     : https://prove2.me/submissions/6a537e88-5876-4261-b37a-1b2ed7437990

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
namespace CrystallineSemistableComparison.Pb.Lat
theorem _root_.solution (i : ℕ) : ι f ξ l M (dpA f ξ l M i) = dpE f ξ l M i := rfl
end CrystallineSemistableComparison.Pb.Lat
