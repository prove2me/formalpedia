-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.AcycPf.vertex_zero_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:27:45.295138+00:00
-- url     : https://prove2.me/submissions/f9dd1a87-dbeb-42bd-8d9a-e27d6b4ae6cb

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AcycPf
namespace LateralTheory.EtaleFoundations.AcycPf
theorem _root_.solution {N : ℕ} (j : Fin 1) : (v0 (N := N)).toOrderHom j = 0 := rfl
end LateralTheory.EtaleFoundations.AcycPf
