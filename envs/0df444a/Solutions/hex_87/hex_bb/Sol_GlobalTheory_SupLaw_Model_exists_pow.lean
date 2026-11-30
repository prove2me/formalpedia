-- Prove2me | solution 1 for GlobalTheory.SupLaw.Model.exists_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:17:13.454133+00:00
-- url     : https://prove2.me/submissions/ca9f8f31-8859-4624-a958-2f43e69a1c7b

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_60.hex_84.Thm_GlobalTheory_TwAll_Model_l_pow_smul_span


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
theorem _root_.solution (i : D.ntw.Tw) (j : ℕ) (f : Pt D j → KK D i) :
    ∃ c : ℕ, ((D.ntw.l i : D.ntw.O i) ^ c) • f ∈ LinearMap.range (intF D i j) := by
  have hl : (1 : ℝ) < D.ntw.l i := by exact_mod_cast (D.ntw.lPrime i).out.one_lt
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (∑ y, ‖D.nth.iC i (f y)‖) hl
  refine ⟨c, l_pow_smul_span (D := rec D (fun _ _ _ _ => 1) (fun _ _ => 1)) (th D (fun _ _ _ _ => 1) (fun _ _ => 1))
    i j true c f (Submodule.subset_span ⟨trivial, fun y => ?_⟩)⟩
  exact (Finset.single_le_sum (f := fun y => ‖D.nth.iC i (f y)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ y)).trans hc.le
end GlobalTheory.SupLaw.Model
