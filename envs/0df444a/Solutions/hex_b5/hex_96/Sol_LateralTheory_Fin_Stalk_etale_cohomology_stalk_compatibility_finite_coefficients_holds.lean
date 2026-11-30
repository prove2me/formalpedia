-- Prove2me | solution 1 for LateralTheory.Fin.Stalk.etale_cohomology_stalk_compatibility_finite_coefficients_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:41:41.203971+00:00
-- url     : https://prove2.me/submissions/94a0ee83-22e1-403a-acbf-a3cee80e09d2

import Definitions.hex_c1.hex_95.Def_Development_EtaleCohomology_KummerTheory_FixStalk
import Definitions.hex_92.hex_f1.Def_Development_EtaleCohomology_KummerTheory_FinStalk
import Theorems.hex_3f.hex_0c.Thm_LateralTheory_Fix_Stalk_intersectionNumber_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.Stalk
namespace LateralTheory.Fin.Stalk
theorem _root_.solution : LateralTheory.KummerTheory.Stalk := by
  apply LateralTheory.Fix.Stalk.intersectionNumber_baseChange
end LateralTheory.Fin.Stalk
