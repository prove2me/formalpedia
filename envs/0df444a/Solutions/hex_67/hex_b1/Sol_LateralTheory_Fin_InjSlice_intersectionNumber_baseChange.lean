-- Prove2me | solution 1 for LateralTheory.Fin.InjSlice.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:55:02.349206+00:00
-- url     : https://prove2.me/submissions/7ad54055-9690-45d4-9390-61d656460bc7

import Definitions.hex_b7.hex_1f.Def_Development_EtaleCohomology_KummerTheory_ForgetInjPf
import Definitions.hex_85.hex_55.Def_Development_EtaleCohomology_KummerTheory_InjSlicePf
import Definitions.hex_42.hex_2e.Def_Development_EtaleCohomology_KummerTheory_FinInjSlice
import Theorems.hex_c8.hex_3f.Thm_LateralTheory_Fin_InjSlice_etale_injective_sheaf_restricts_to_slice_injective_in_local_homotopy_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.InjSlice
namespace LateralTheory.Fin.InjSlice
theorem _root_.solution : LateralTheory.KummerTheory.InjSlice := etale_injective_sheaf_restricts_to_slice_injective_in_local_homotopy_a
end LateralTheory.Fin.InjSlice
