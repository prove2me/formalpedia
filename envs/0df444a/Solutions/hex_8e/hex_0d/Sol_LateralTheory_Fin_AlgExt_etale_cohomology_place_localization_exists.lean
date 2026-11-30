-- Prove2me | solution 1 for LateralTheory.Fin.AlgExt.etale_cohomology_place_localization_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:08:59.626324+00:00
-- url     : https://prove2.me/submissions/de1f2c01-bdb9-4a28-8878-51db10a48e89

import Definitions.hex_8f.hex_fb.Def_Development_EtaleCohomology_KummerTheory_PlaceResGoodPf
import Definitions.hex_3b.hex_3f.Def_Development_EtaleCohomology_KummerTheory_PlaceStepPf
import Definitions.hex_c9.hex_ae.Def_Development_EtaleCohomology_KummerTheory_PlaceExPfZorn
import Definitions.hex_95.hex_cf.Def_Development_EtaleCohomology_KummerTheory_PlacePfVal
import Definitions.hex_43.hex_b1.Def_Development_EtaleCohomology_KummerTheory_AlgExtPf
import Definitions.hex_f5.hex_71.Def_Development_EtaleCohomology_KummerTheory_FinAlgExt
import Theorems.hex_78.hex_80.Thm_LateralTheory_Fin_AlgExt_etale_cohomology_place_localization_inductive_extension
import Theorems.hex_2b.hex_5c.Thm_LateralTheory_KummerTheory_PlaceEx_of_step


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
theorem _root_.solution : LateralTheory.KummerTheory.PlaceEx := by
  apply LateralTheory.KummerTheory.PlaceEx_of_step <;> first | exact etale_cohomology_place_localization_inductive_extension
end LateralTheory.Fin.AlgExt
