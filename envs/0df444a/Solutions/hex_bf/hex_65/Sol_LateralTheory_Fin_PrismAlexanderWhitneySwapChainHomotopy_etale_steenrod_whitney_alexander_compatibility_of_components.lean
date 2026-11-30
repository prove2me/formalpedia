-- Prove2me | solution 1 for LateralTheory.Fin.PrismAlexanderWhitneySwapChainHomotopy.etale_steenrod_whitney_alexander_compatibility_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:58:10.169021+00:00
-- url     : https://prove2.me/submissions/a9ab6802-15e7-42d7-a2fe-07d6f74ef2b0

import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
import Definitions.hex_56.hex_f6.Def_Development_EtaleCohomology_TateTwists_LeafAwPf
import Definitions.hex_c0.hex_68.Def_Development_EtaleCohomology_TateTwists_LeafWaPf
import Definitions.hex_76.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleSteenrodPrismHomotopyOfAcyclicAlexanderWhit
import Definitions.hex_bc.hex_df.Def_Development_EtaleCohomology_TateTwists_EtaleSteenrodWhitneyAlexanderCompatibilityOfComp
import Theorems.hex_38.hex_33.Thm_LateralTheory_Fin_PrismAlexanderWhitneySwapChainHomotopy_etale_steenrod_alexander_whitney_compatibility_of_components
import Theorems.hex_a7.hex_9b.Thm_LateralTheory_EtaleFoundations_SteenPf_leaf_wa_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.PrismAlexanderWhitneySwapChainHomotopy
namespace LateralTheory.Fin.PrismAlexanderWhitneySwapChainHomotopy
theorem _root_.solution : LateralTheory.EtaleFoundations.SteenPf.leaf_wa := by
  apply LateralTheory.EtaleFoundations.SteenPf.leaf_wa_of <;> first | exact etale_steenrod_alexander_whitney_compatibility_of_components
end LateralTheory.Fin.PrismAlexanderWhitneySwapChainHomotopy
