-- Prove2me | solution 1 for GlobalTheory.T.integral_functional_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:20:38.582733+00:00
-- url     : https://prove2.me/submissions/bc0419bf-495e-421e-afac-f864ef895503

import Mathlib
import Definitions.hex_41.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFunctionalExtension
import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_c4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFunctionalExtensionStatement
import Theorems.hex_cb.hex_42.Thm_GlobalTheory_integral_form_extend_of_saturated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (X : Type) [AddCommGroup X] [Module C X] [Module O X] [IsScalarTower O C X] (L : Submodule O X) (S : Submodule C X) (f : X →ₗ[C] C), v.Integers O → L.FG → (∀ x ∈ L, x ∈ S → f x ∈ (algebraMap O C).range) → ∃ F : X →ₗ[C] C, (∀ x ∈ L, F x ∈ (algebraMap O C).range) ∧ ∀ x ∈ L, x ∈ S → F x = f x := by
  first | exact @GlobalTheory.integral_form_extend_of_saturated | exact GlobalTheory.integral_form_extend_of_saturated | (intros; apply GlobalTheory.integral_form_extend_of_saturated <;> assumption)
end _root_.GlobalTheory.T
