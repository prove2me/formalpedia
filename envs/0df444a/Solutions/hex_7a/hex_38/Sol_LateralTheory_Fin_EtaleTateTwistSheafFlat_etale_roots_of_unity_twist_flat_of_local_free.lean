-- Prove2me | solution 1 for LateralTheory.Fin.EtaleTateTwistSheafFlat.etale_roots_of_unity_twist_flat_of_local_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:07:40.757519+00:00
-- url     : https://prove2.me/submissions/d8b78c00-01ac-41f4-b695-928dd8c66597

import Definitions.hex_cc.hex_ff.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsFlatOfQuotientIso
import Definitions.hex_c9.hex_21.Def_Development_EtaleCohomology_TateTwists_EtaleRootsOfUnityTwistFlatOfLocalFree
import Theorems.hex_07.hex_a5.Thm_LateralTheory_EtaleFoundations_etale_tate_twist_sections_flat_of_quotient_iso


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
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleTateTwistSheafFlat := by
  apply LateralTheory.EtaleFoundations.etale_tate_twist_sections_flat_of_quotient_iso
end LateralTheory.Fin.EtaleTateTwistSheafFlat
