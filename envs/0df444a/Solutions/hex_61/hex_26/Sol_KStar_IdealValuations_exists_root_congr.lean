-- Prove2me | solution 1 for KStar.IdealValuations.exists_root_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:14:14.533582+00:00
-- url     : https://prove2.me/submissions/2dbe7cd5-187d-40a7-a62e-faad608e8f26

import Definitions.hex_dd.hex_3e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
import Definitions.hex_7c.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRootCongruence
import Definitions.hex_e1.hex_11.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocRootsY
import Theorems.hex_0b.hex_7e.Thm_UpperTheory_Reformulated_B_ExistsRootCongruence_exists_root_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar.TotallyRealRoots
open KStar KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
namespace KStar.IdealValuations
theorem _root_.solution {x : PadicAlgCl l} (hx : ‖x‖ = 1) :
    ∃ (m : ℕ) (ζ : PadicAlgCl l), ¬ l ∣ m ∧ ζ ^ m = 1 ∧ ‖x - ζ‖ < 1 :=
  _root_.UpperTheory.Reformulated.B.ExistsRootCongruence.exists_root_congr hx
end KStar.IdealValuations
