-- Prove2me | solution 1 for LateralTheory.Fin.Limit.etale_limit_extension_groups_henselian_in_inverse_limits_assembly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:54:31.451722+00:00
-- url     : https://prove2.me/submissions/240f9532-c851-44a8-9b9b-3021718a912f

import Definitions.hex_0e.hex_10.Def_Development_EtaleCohomology_KummerTheory_LimExtHlPf
import Definitions.hex_c8.hex_e7.Def_Development_EtaleCohomology_KummerTheory_LimLHPf
import Definitions.hex_c5.hex_64.Def_Development_EtaleCohomology_KummerTheory_LimAssemblePf
import Definitions.hex_24.hex_9a.Def_Development_EtaleCohomology_KummerTheory_LimitPf
import Definitions.hex_38.hex_95.Def_Development_EtaleCohomology_KummerTheory_FinLimit
import Theorems.hex_d3.hex_45.Thm_LateralTheory_KummerTheory_LimExtHl_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.Limit
namespace LateralTheory.Fin.Limit
theorem _root_.solution : LateralTheory.KummerTheory.LimExtHl := by
  apply LateralTheory.KummerTheory.LimExtHl_of
end LateralTheory.Fin.Limit
