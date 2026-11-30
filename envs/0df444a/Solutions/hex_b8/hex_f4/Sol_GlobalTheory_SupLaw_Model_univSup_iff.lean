-- Prove2me | solution 1 for GlobalTheory.SupLaw.Model.univSup_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:16:09.588126+00:00
-- url     : https://prove2.me/submissions/29b7041a-4eed-40f3-9cc6-560b8ad6e16c

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Theorems.hex_a3.hex_6d.Thm_GlobalTheory_TwAll_Model_inv_smul_span
import Theorems.hex_7b.hex_c2.Thm_GlobalTheory_TwAll_Model_l_ne_zero
import Theorems.hex_60.hex_84.Thm_GlobalTheory_TwAll_Model_l_pow_smul_span
import Theorems.hex_06.hex_e1.Thm_GlobalTheory_TwAll_Model_smul_l_pow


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
theorem _root_.solution (E : XD D) : UnivSup D E ↔ UnivBdd D.nth E := by
  constructor
  · intro h i hi j hj b a ha
    obtain ⟨c, hc⟩ := h i hi j hj b a ha
    refine ⟨c, fun Q M h1 h2 h3 h4 => ?_⟩
    obtain ⟨Xi, e, hX⟩ := hc Q M h1 h2 h3 h4
    refine ⟨Xi, e, fun δ => ⟨(hX δ).1, ?_⟩⟩
    have := inv_smul_span D.nth i j b c _ (hX δ).2
    rwa [smul_l_pow, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (l_ne_zero D.nth i)), one_smul] at this
  · intro h i hi j hj b a ha
    obtain ⟨c, hc⟩ := h i hi j hj b a ha
    refine ⟨c, fun Q M h1 h2 h3 h4 => ?_⟩
    obtain ⟨Xi, e, hX⟩ := hc Q M h1 h2 h3 h4
    exact ⟨Xi, e, fun δ => ⟨(hX δ).1, l_pow_smul_span D.nth i j b c _ (hX δ).2⟩⟩
end GlobalTheory.SupLaw.Model
