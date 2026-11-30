-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.AwPf.sb_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:28:06.757133+00:00
-- url     : https://prove2.me/submissions/e57c771c-9be0-4dae-ab1c-df429f3b439b

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_56.hex_f6.Def_Development_EtaleCohomology_TateTwists_LeafAwPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AwPf
namespace LateralTheory.EtaleFoundations.AwPf
theorem _root_.solution {n : ℕ} (j l : ℕ) (h : j + l ≤ n) (i : Fin (l + 1)) :
    (((sb j l h).toOrderHom i : Fin (n + 1)) : ℕ) = i + j := rfl
end LateralTheory.EtaleFoundations.AwPf
