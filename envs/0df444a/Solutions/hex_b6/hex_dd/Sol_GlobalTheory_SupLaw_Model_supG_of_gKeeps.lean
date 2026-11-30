-- Prove2me | solution 1 for GlobalTheory.SupLaw.Model.supG_of_gKeeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:19:44.599122+00:00
-- url     : https://prove2.me/submissions/87f295df-072c-4b0c-b104-0741ec7304c8

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Theorems.hex_66.hex_b3.Thm_GlobalTheory_TwAll_Model_bsup_stable_of_gKeeps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.SupLaw GlobalTheory.SupLaw.Model
open GlobalTheory.TwAll GlobalTheory.TwAll.Model
variable (D : D7)
namespace GlobalTheory.SupLaw.Model
theorem _root_.solution (h : GKeeps D.nth) : SupG D := fun i hi j hj b g f hf =>
  bsup_stable_of_gKeeps D.nth h i hi j hj b g ⟨f, hf, rfl⟩
end GlobalTheory.SupLaw.Model
