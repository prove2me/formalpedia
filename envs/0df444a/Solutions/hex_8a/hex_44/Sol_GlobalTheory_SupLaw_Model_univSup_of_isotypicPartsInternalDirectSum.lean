-- Prove2me | solution 1 for GlobalTheory.SupLaw.Model.univSup_of_isotypicPartsInternalDirectSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:19:46.642399+00:00
-- url     : https://prove2.me/submissions/3fdc74bd-7899-4d96-a2e7-a2ef3a070b93

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Theorems.hex_b8.hex_f4.Thm_GlobalTheory_SupLaw_Model_univSup_iff
import Theorems.hex_bb.hex_13.Thm_GlobalTheory_TwAll_Model_uniformBound_of_admissibleIntegral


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
theorem _root_.solution (E : XD D) (h : IsotypicPartsInternalDirectSum D.nexp E) : UnivSup D E :=
  (univSup_iff D E).2 (uniformBound_of_admissibleIntegral D.nth h)
end GlobalTheory.SupLaw.Model
