-- Prove2me | solution 1 for LateralTheory.Fin.EtalePrimitiveRootsExistLocally.etale_locally_exists_primitive_root_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:56.856947+00:00
-- url     : https://prove2.me/submissions/1d44212a-8a68-4647-a3d9-2cd0a0013318

import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Definitions.hex_c4.hex_32.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyPrimaryLocalization
import Theorems.hex_30.hex_58.Thm_LateralTheory_EtaleFoundations_etale_locally_exists_primitive_root_of_unity_of_invertible_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtalePrimitiveRootsExistLocally
namespace LateralTheory.Fin.EtalePrimitiveRootsExistLocally
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder := by
  apply LateralTheory.EtaleFoundations.etale_locally_exists_primitive_root_of_unity_of_invertible_order
end LateralTheory.Fin.EtalePrimitiveRootsExistLocally
