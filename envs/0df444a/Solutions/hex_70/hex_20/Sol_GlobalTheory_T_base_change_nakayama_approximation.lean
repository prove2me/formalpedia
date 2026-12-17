-- Prove2me | solution 1 for GlobalTheory.T.base_change_nakayama_approximation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:28:45.802194+00:00
-- url     : https://prove2.me/submissions/2da153da-852c-4cf6-8f57-b3fca222935a

import Mathlib
import Definitions.hex_82.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeNakayamaApproximation
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_ad.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeNakayamaApproximationStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4d.hex_66.Thm_GlobalTheory_RingChain_modIso_tensor_mod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RingChain
open scoped TensorProduct Pointwise ChangeOfRings
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] (a : A) (g : R), algebraMap A R a = g → ModIso R a → ∀ (M M' : Type) [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module R M'] (e : R ⊗[A] M ≃ₗ[R] M'), (∀ z : M', ∃ y : M, z - e (1 ⊗ₜ y) ∈ g • (⊤ : Submodule R M')) ∧ ∀ y : M, e (1 ⊗ₜ y) ∈ g • (⊤ : Submodule R M') → y ∈ a • (⊤ : Submodule A M) := by
  first | exact @GlobalTheory.RingChain.modIso_tensor_mod | exact GlobalTheory.RingChain.modIso_tensor_mod | (intros; apply GlobalTheory.RingChain.modIso_tensor_mod <;> assumption)
end _root_.GlobalTheory.T
