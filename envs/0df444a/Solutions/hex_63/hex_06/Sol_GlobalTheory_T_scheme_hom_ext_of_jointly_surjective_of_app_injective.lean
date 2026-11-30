-- Prove2me | solution 1 for GlobalTheory.T.scheme_hom_ext_of_jointly_surjective_of_app_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:11.339742+00:00
-- url     : https://prove2.me/submissions/157fd2c8-f9a5-40b5-8b4e-d64ac58ad4b7

import Mathlib
import Definitions.hex_a9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchemeHomExtOfJointlyInjective
import Mathlib
import Definitions.hex_34.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchemeHomExtOfJointlyInjectiveStatement
import Theorems.hex_99.hex_8d.Thm_GlobalTheory_scheme_hom_ext_of_jointly_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Z Z₁ Z₂ X : Scheme.{0}) (e₁ : Z₁ ⟶ Z) (e₂ : Z₂ ⟶ Z), (∀ z : Z, (∃ z₁, e₁ z₁ = z) ∨ ∃ z₂, e₂ z₂ = z) → (∀ (W : Z.Opens) (a b : Γ(Z, W)), e₁.app W a = e₁.app W b → e₂.app W a = e₂.app W b → a = b) → ∀ f g : Z ⟶ X, e₁ ≫ f = e₁ ≫ g → e₂ ≫ f = e₂ ≫ g → f = g := by
  first | exact @GlobalTheory.scheme_hom_ext_of_jointly_injective | exact GlobalTheory.scheme_hom_ext_of_jointly_injective | (intros; apply GlobalTheory.scheme_hom_ext_of_jointly_injective <;> assumption)
end _root_.GlobalTheory.T
