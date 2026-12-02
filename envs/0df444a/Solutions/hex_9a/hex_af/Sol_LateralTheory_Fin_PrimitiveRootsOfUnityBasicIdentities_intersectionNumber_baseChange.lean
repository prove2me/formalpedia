-- Prove2me | solution 1 for LateralTheory.Fin.PrimitiveRootsOfUnityBasicIdentities.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:57:40.462136+00:00
-- url     : https://prove2.me/submissions/d4da6f40-5091-4125-a8dd-f9abdd8b6c92

import Definitions.hex_e4.hex_5e.Def_Development_EtaleCohomology_TateTwists_CyclotomicPrimitiveRootProductIdentitiesOfAdjoin
import Definitions.hex_81.hex_88.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyPrimaryPartBasic
import Theorems.hex_30.hex_98.Thm_LateralTheory_Fin_PrimitiveRootsOfUnityBasicIdentities_etale_torsion_cohomology_primary_part_basic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.PrimitiveRootsOfUnityBasicIdentities
namespace LateralTheory.Fin.PrimitiveRootsOfUnityBasicIdentities
theorem _root_.solution : LateralTheory.EtaleFoundations.PrimitiveRootsOfUnityBasicIdentities := etale_torsion_cohomology_primary_part_basic
end LateralTheory.Fin.PrimitiveRootsOfUnityBasicIdentities
