-- Prove2me | solution 1 for LateralTheory.Fin.AlgExt.etale_cohomology_place_localization_inductive_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:04:03.193847+00:00
-- url     : https://prove2.me/submissions/052b4389-d40d-4542-bd55-83434a532cc9

import Definitions.hex_8f.hex_fb.Def_Development_EtaleCohomology_KummerTheory_PlaceResGoodPf
import Definitions.hex_3b.hex_3f.Def_Development_EtaleCohomology_KummerTheory_PlaceStepPf
import Definitions.hex_c9.hex_ae.Def_Development_EtaleCohomology_KummerTheory_PlaceExPfZorn
import Definitions.hex_95.hex_cf.Def_Development_EtaleCohomology_KummerTheory_PlacePfVal
import Definitions.hex_43.hex_b1.Def_Development_EtaleCohomology_KummerTheory_AlgExtPf
import Definitions.hex_f5.hex_71.Def_Development_EtaleCohomology_KummerTheory_FinAlgExt
import Theorems.hex_19.hex_f6.Thm_LateralTheory_Fin_AlgExt_etale_cohomology_place_restriction_good_reduction
import Theorems.hex_1e.hex_bd.Thm_LateralTheory_KummerTheory_PlaceStep_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.AlgExt
namespace LateralTheory.Fin.AlgExt
theorem _root_.solution : LateralTheory.KummerTheory.PlaceStep := by
  apply LateralTheory.KummerTheory.PlaceStep_of <;> first | exact etale_cohomology_place_restriction_good_reduction
end LateralTheory.Fin.AlgExt
