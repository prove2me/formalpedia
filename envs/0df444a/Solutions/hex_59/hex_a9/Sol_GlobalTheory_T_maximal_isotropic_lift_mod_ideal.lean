-- Prove2me | solution 1 for GlobalTheory.T.maximal_isotropic_lift_mod_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:41:42.450051+00:00
-- url     : https://prove2.me/submissions/26f2a237-a133-493c-a8a8-283fd96faaa9

import Mathlib
import Definitions.hex_d0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIsotropicLiftModIdeal
import Mathlib
import Definitions.hex_a2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIsotropicLiftModIdealStatement
import Theorems.hex_d9.hex_68.Thm_GlobalTheory_isotropic_summand_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (I : Ideal R) (D : Type) [AddCommGroup D] [Module R D] [Module.Finite R D] [Module.Projective R D] (φ : D →ₗ[R] D →ₗ[R] R), I ^ 2 = ⊥ → IsUnit (2 : R) → (∀ x y, φ x y = -φ y x) → (∀ l : D →ₗ[R] R, ∃ z, ∀ x, l x - φ x z ∈ I) → ∀ F N : Submodule R D, IsCompl F N → (∀ x ∈ F, ∀ y ∈ F, φ x y ∈ I) → ∃ E N' : Submodule R D, IsCompl E N' ∧ (∀ x ∈ E, ∀ y ∈ E, φ x y = 0) ∧ E ⊔ I • (⊤ : Submodule R D) = F ⊔ I • (⊤ : Submodule R D) := by
  first | exact @GlobalTheory.isotropic_summand_lift | exact GlobalTheory.isotropic_summand_lift | (intros; apply GlobalTheory.isotropic_summand_lift <;> assumption)
end _root_.GlobalTheory.T
