-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_local_property_basic_closure_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:39:35.867141+00:00
-- url     : https://prove2.me/submissions/d77fbd21-01ec-4f61-8c18-a039f63cba52

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e3.hex_72.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosure
import Definitions.hex_17.hex_35.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosureProperties
import Theorems.hex_76.hex_c7.Thm_LateralTheory_EtaleFoundations_LocBasicPf_loc_top
import Theorems.hex_1e.hex_60.Thm_LateralTheory_EtaleFoundations_LocBasicPf_loc_mono
import Theorems.hex_35.hex_de.Thm_LateralTheory_EtaleFoundations_LocBasicPf_loc_and
import Theorems.hex_82.hex_25.Thm_LateralTheory_EtaleFoundations_LocBasicPf_loc_pull
import Theorems.hex_f8.hex_aa.Thm_LateralTheory_EtaleFoundations_LocBasicPf_loc_trans
import Theorems.hex_cb.hex_d9.Thm_LateralTheory_EtaleFoundations_LocBasicPf_loc_finite
import Theorems.hex_f4.hex_3e.Thm_LateralTheory_EtaleFoundations_LocBasicPf_loc_empty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.EtaleFoundations.LocBasicPf
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleLocalPropertyBasicClosure :=
  ⟨loc_top, loc_mono, loc_and, loc_pull, loc_trans, fun U ι _ P h => loc_finite U ι P h,
    fun U _ P => loc_empty U P⟩
end LateralTheory.EtaleFoundations
