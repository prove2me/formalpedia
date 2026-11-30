-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_Pb_Lat___ofW_7672a20b59cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:46.953581+00:00
-- url     : https://prove2.me/submissions/ed07ec2b-b7c8-4e1f-9181-21ff5f467ffe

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
theorem _root_.solution (w : W) : ι f ξ l M (ofW f ξ l M w) = f w := rfl
end CrystallineSemistableComparison.Pb.Lat
