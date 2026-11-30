-- Prove2me | solution 1 for GlobalTheory.T.two_dim_rep_quadratic_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:15.739395+00:00
-- url     : https://prove2.me/submissions/6f4d79ee-ba47-4cab-b321-2eed7b2d6d8f

import Mathlib
import Definitions.hex_f5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoDimRepQuadraticRelation
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_38.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoDimRepQuadraticRelationStatement
import Theorems.hex_ac.hex_f5.Thm_GlobalTheory_CayleyHamiltonId_isotypic_of_quadratic_relation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [IsAlgClosed E], (2 : E) ≠ 0 → ∀ {G : Type} [Group G] (ρ : G →* GL (Fin 2) E), (∀ W : Submodule E (Fin 2 → E), (∀ g w, w ∈ W → (ρ g : Matrix (Fin 2) (Fin 2) E) *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤) → ∀ {U : Type} [AddCommGroup U] [Module E U] [FiniteDimensional E U] (σ : G →* Module.End E U), (∀ g, σ g * σ g - Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) E) • σ g + Matrix.det (ρ g : Matrix (Fin 2) (Fin 2) E) • (1 : Module.End E U) = 0) → ∃ (m : ℕ) (π : Fin m → U →ₗ[E] (Fin 2 → E)) (s : Fin m → (Fin 2 → E) →ₗ[E] U), (∀ i g, π i ∘ₗ σ g = Matrix.toLin' (ρ g : Matrix (Fin 2) (Fin 2) E) ∘ₗ π i) ∧ (∀ i g, σ g ∘ₗ s i = s i ∘ₗ Matrix.toLin' (ρ g : Matrix (Fin 2) (Fin 2) E)) ∧ (∀ i j, π i ∘ₗ s j = if i = j then LinearMap.id else 0) ∧ ∑ i, s i ∘ₗ π i = LinearMap.id := by
  first | exact @GlobalTheory.CayleyHamiltonId.isotypic_of_quadratic_relation | exact GlobalTheory.CayleyHamiltonId.isotypic_of_quadratic_relation | (intros; apply GlobalTheory.CayleyHamiltonId.isotypic_of_quadratic_relation <;> assumption)
end _root_.GlobalTheory.T
