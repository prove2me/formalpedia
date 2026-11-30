-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_cup_alexanderWhitney_uniqueness_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:32:16.430578+00:00
-- url     : https://prove2.me/submissions/87acf288-3e5f-4320-b20a-86f51a92c214

import Definitions.hex_98.hex_63.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupCochainExistsForPairing
import Definitions.hex_be.hex_7f.Def_Development_EtaleCohomology_TateTwists_FreeExt
import Definitions.hex_bd.hex_fe.Def_Development_EtaleCohomology_TateTwists_EtaleCupAlexanderWhitneyUniquenessHolds
import Theorems.hex_6c.hex_45.Thm_LateralTheory_EtaleFoundations_AwExPf_ev_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleAlexanderWhitneyCupCochainUnique := by
  intro R _ I J K μ E n m k hk α β γ γ' h h'
  exact LateralTheory.EtaleFoundations.AwExPf.ev_ext _ _ fun N w hw U x => (h N w hw U x).trans (h' N w hw U x).symm
end LateralTheory.EtaleFoundations
