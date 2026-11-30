-- Prove2me | solution 1 for LateralTheory.Fin.EtaleTateTwistSheafFlat.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:09:34.893757+00:00
-- url     : https://prove2.me/submissions/eb85e2e5-c7a6-4e98-bc0c-d49c8d901a1d

import Definitions.hex_cc.hex_ff.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsFlatOfQuotientIso
import Definitions.hex_c9.hex_21.Def_Development_EtaleCohomology_TateTwists_EtaleRootsOfUnityTwistFlatOfLocalFree
import Theorems.hex_7a.hex_38.Thm_LateralTheory_Fin_EtaleTateTwistSheafFlat_etale_roots_of_unity_twist_flat_of_local_free

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleTateTwistSheafFlat
namespace LateralTheory.Fin.EtaleTateTwistSheafFlat
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleTateTwistSheafFlat := etale_roots_of_unity_twist_flat_of_local_free
end LateralTheory.Fin.EtaleTateTwistSheafFlat
