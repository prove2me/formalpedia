-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Lat.dpComap_dpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:18:49.8414+00:00
-- url     : https://prove2.me/submissions/f72bf0af-8dd6-4fd0-9854-f566665b13d8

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
variable {A B : Type} [CommRing A] [CommRing B] (ι : A →+* B) {J : Ideal B} (δ : DividedPowers J)
variable {ι δ}
namespace CrystallineSemistableComparison.Pb.Lat
theorem _root_.solution (hι : Function.Injective ι) (h : DPClosed ι δ) {n : ℕ} {x : A} (hx : ι x ∈ J) :
    ι ((dpComap hι h).dpow n x) = δ.dpow n (ι x) := dpowC_spec h hx
end CrystallineSemistableComparison.Pb.Lat
