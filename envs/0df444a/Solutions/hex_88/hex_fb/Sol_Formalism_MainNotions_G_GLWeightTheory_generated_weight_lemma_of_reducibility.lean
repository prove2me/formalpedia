-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.generated_weight_lemma_of_reducibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:39:58.824191+00:00
-- url     : https://prove2.me/submissions/5eb0adb3-141f-438f-bbce-3b61fa639635

import Definitions.hex_60.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedWeightLemmaOfFormulas
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_bd.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedWeightLemmaOfReducibility
import Theorems.hex_39.hex_7e.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_formula_char_zero
import Theorems.hex_48.hex_bc.Thm_Formalism_MainNotions_G_GLWeightTheory_dividedPower_formula_char_zero
import Theorems.hex_70.hex_f5.Thm_Formalism_MainNotions_G_GLWeightTheory_generated_weight_lemma_of_formulas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (hV1 : ValuationsAdditive D) : ShaLengthVersionTwo D :=
  generated_weight_lemma_of_formulas D h2 hV1 dividedPower_formula_char_zero binomial_formula_char_zero
end Formalism.MainNotions.G.GLWeightTheory
