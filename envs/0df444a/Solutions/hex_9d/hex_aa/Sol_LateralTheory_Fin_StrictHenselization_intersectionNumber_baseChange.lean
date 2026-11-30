-- Prove2me | solution 1 for LateralTheory.Fin.StrictHenselization.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:42.017536+00:00
-- url     : https://prove2.me/submissions/70fdf8fa-1f15-4305-87e7-5f32790ba2cb

import Definitions.hex_26.hex_ce.Def_Development_EtaleCohomology_KummerTheory_SHenCutPf
import Definitions.hex_c2.hex_40.Def_Development_EtaleCohomology_KummerTheory_FinSHen
import Theorems.hex_fc.hex_5b.Thm_LateralTheory_Fin_StrictHenselization_etale_strict_henselization_cohomology_stalk_in_local_homotopy_assembly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.StrictHenselization
namespace LateralTheory.Fin.StrictHenselization
theorem _root_.solution : LateralTheory.KummerTheory.StrictHenselization := etale_strict_henselization_cohomology_stalk_in_local_homotopy_assembly
end LateralTheory.Fin.StrictHenselization
