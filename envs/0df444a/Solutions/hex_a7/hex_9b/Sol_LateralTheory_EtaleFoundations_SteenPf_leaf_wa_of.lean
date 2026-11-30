-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.SteenPf.leaf_wa_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:53:05.444929+00:00
-- url     : https://prove2.me/submissions/318b47d3-fa7a-437c-b584-17adc58b630b

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_c0.hex_68.Def_Development_EtaleCohomology_TateTwists_LeafWaPf
import Theorems.hex_84.hex_e7.Thm_LateralTheory_EtaleFoundations_SteenPf_leaf_wa_of_aw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
open LateralTheory.EtaleFoundations.SteenPf
namespace LateralTheory.EtaleFoundations.SteenPf
theorem _root_.solution (hAW : leaf_aw) : leaf_wa := leaf_wa_of_aw hAW
end LateralTheory.EtaleFoundations.SteenPf
