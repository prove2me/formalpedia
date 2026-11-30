-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_tensor_triple_product_leibniz_of_separated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:37:04.649157+00:00
-- url     : https://prove2.me/submissions/55539407-7015-4e89-969e-a454b41e11a5

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_90.hex_a0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductOfFamilyAndLeibniz
import Definitions.hex_80.hex_2c.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductLeibnizOfSeparated
import Theorems.hex_f7.hex_65.Thm_LateralTheory_EtaleFoundations_EtaleTensorTripleProductLeibnizSeparated_res_map
import Theorems.hex_c1.hex_63.Thm_LateralTheory_EtaleFoundations_EtaleTensorTripleProductLeibnizSeparated_res_add
import Theorems.hex_d6.hex_b2.Thm_LateralTheory_EtaleFoundations_EtaleTensorTripleProductLeibnizSeparated_res_usmul
import Theorems.hex_99.hex_97.Thm_LateralTheory_EtaleFoundations_EtaleTensorTripleProductLeibnizSeparated_loc_mono
import Theorems.hex_57.hex_66.Thm_LateralTheory_EtaleFoundations_EtaleTensorTripleProductLeibnizSeparated_leib_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations.EtaleTensorTripleProductLeibnizSeparated
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (hsep : LateralTheory.EtaleFoundations.EtaleTensorTripleProductLeibnizSeparated.SecSep) :
    LateralTheory.EtaleFoundations.EtaleTensorTripleProductLeibniz := by
  intro R _ I J K T τ hτ M L μ' ν' m hnat heq U s t w h a b
  apply hsep R (L.X (w + 1)) U
  refine loc_mono (hτ.1 U s a) ?_
  rintro V g ⟨x, hx⟩
  rw [res_map, hnat, res_add, res_usmul, hnat, hnat, res_map, res_map, ← hx, leib_lift τ μ' ν' m heq]
end LateralTheory.EtaleFoundations
