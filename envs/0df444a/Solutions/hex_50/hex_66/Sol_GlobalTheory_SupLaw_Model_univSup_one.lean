-- Prove2me | solution 1 for GlobalTheory.SupLaw.Model.univSup_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:31:12.655789+00:00
-- url     : https://prove2.me/submissions/2116dd1f-2f14-4d5c-8958-3fae63559f58

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Theorems.hex_d7.hex_cf.Thm_GlobalTheory_SupLaw_Model_goodFiltration_eq_top
import Theorems.hex_87.hex_bb.Thm_GlobalTheory_SupLaw_Model_exists_pow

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
variable (A : ∀ (i : D.ntw.Tw) (j : ℕ), ℕ → PlE D.host → Module.End (KK D i) (Pt D j → KK D i))
  (s : ∀ i : D.ntw.Tw, ℕ → KK D i)
namespace GlobalTheory.SupLaw.Model
theorem _root_.solution : UnivSup (rec D A fun _ _ => 1) (dat D A fun _ _ => 1) := by
  intro i _ j _ b a _
  obtain ⟨c, hc⟩ := exists_pow D i j a
  refine ⟨c, fun Q M _ _ _ _ => ⟨Finsupp.single 0 a, ?_, fun δ => ⟨by rw [goodFiltration_eq_top]; trivial, ?_⟩⟩⟩
  · rw [Finsupp.sum_single_index (by exact TensorProduct.zero_tmul _ _)]
    exact congrArg (· ⊗ₜ _) (one_smul _ _)
  · classical
    rw [Finsupp.single_apply]
    split_ifs
    · exact hc
    · rw [smul_zero]; exact zero_mem _
end GlobalTheory.SupLaw.Model
