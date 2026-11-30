-- Prove2me | solution 1 for GlobalTheory.T.unitary_cocycle_representation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:38:05.211912+00:00
-- url     : https://prove2.me/submissions/e206c3d7-bf13-4b7c-a7b0-3f801cfd7471

import Mathlib
import Definitions.hex_d4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCocycleRepresentation
import Mathlib
import Definitions.hex_ff.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCocycleRepresentationStatement
import Theorems.hex_9d.hex_db.Thm_GlobalTheory_matrices_unitary_hom_of_linearIndependent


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
theorem _root_.solution : ∀ (G : Type) [Group G] (K : Set G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ), (1 : G) ∈ K → (∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) → (∀ k ∈ K, k⁻¹ ∈ K) → LinearIndependent ℂ b → (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) → (∀ k ∈ K, A k ∈ Matrix.unitaryGroup (Fin m) ℂ) → A 1 = 1 ∧ (∀ k ∈ K, ∀ k' ∈ K, A (k * k') = A k * A k') ∧ ∀ k ∈ K, A k⁻¹ = star (A k) := by
  first | exact @GlobalTheory.matrices_unitary_hom_of_linearIndependent | exact GlobalTheory.matrices_unitary_hom_of_linearIndependent | (intros; apply GlobalTheory.matrices_unitary_hom_of_linearIndependent <;> assumption)
end _root_.GlobalTheory.T
