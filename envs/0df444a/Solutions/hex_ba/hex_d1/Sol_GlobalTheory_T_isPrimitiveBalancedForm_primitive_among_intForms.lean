-- Prove2me | solution 1 for GlobalTheory.T.isPrimitiveBalancedForm_primitive_among_intForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:12:40.564249+00:00
-- url     : https://prove2.me/submissions/8e147fa2-ac35-49fe-9f8d-d6fa0d4e4022

import Mathlib
import Definitions.hex_f9.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveBalancedFormPrimitiveAmongIntForms
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_6d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveBalancedFormPrimitiveAmongIntFormsStatement
import Theorems.hex_a5.hex_a3.Thm_GlobalTheory_PolFan_isPrim_eq_one_of_smul_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] (bar : O → O) {X : Type} [AddCommGroup X] [Module O X] (β : LinearMap.BilinForm ℤ X) (hβ : β ∈ balForms bar X), IsPrim bar (⟨β, hβ⟩ : balForms bar X) →
  ∀ (k : ℕ) (β' : LinearMap.BilinForm ℤ X), (k : ℤ) • β' = β → k = 1 := by
  first | exact @GlobalTheory.PolFan.isPrim_eq_one_of_smul_eq | exact GlobalTheory.PolFan.isPrim_eq_one_of_smul_eq | (intros; apply GlobalTheory.PolFan.isPrim_eq_one_of_smul_eq <;> assumption)
end _root_.GlobalTheory.T
