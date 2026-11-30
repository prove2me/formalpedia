-- Prove2me | solution 1 for GlobalTheory.T.semisimple_equivariant_projection_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:18:00.824416+00:00
-- url     : https://prove2.me/submissions/0b4728f4-884a-4f81-866d-994306d5512e

import Mathlib
import Definitions.hex_ec.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEquivariantProjectionUnique
import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_3b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEquivariantProjectionUniqueStatement
import Theorems.hex_f7.hex_71.Thm_GlobalTheory_LocFinIso_hermitian_matrix_of_commuting_idempotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] (K : Set G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (h1 : (1 : G) ∈ K) (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) (hst : ∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D), IsSemisimpleModule (MonoidAlgebra ℂ (subK K h1 hmul)) (repD ρ D K h1 hmul hst).asModule → ∀ (P : (repD ρ D K h1 hmul hst).asModule →ₗ[MonoidAlgebra ℂ (subK K h1 hmul)] (repD ρ D K h1 hmul hst).asModule), (∀ v, P (P v) = P v) → (∀ g : (repD ρ D K h1 hmul hst).asModule →ₗ[MonoidAlgebra ℂ (subK K h1 hmul)] (repD ρ D K h1 hmul hst).asModule, ∀ v, P (g v) = g (P v)) → ∀ (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ) (hbD : ∀ i, b i ∈ D), LinearIndependent ℂ b → (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) → (∀ k ∈ K, A k ∈ Matrix.unitaryGroup (Fin m) ℂ) → ∃ Pm : Matrix (Fin m) (Fin m) ℂ, (∀ j, ((toEndD ρ D K h1 hmul hst P ⟨b j, hbD j⟩ : D) : V) = ∑ i, Pm i j • b i) ∧ star Pm = Pm := by
  first | exact @GlobalTheory.LocFinIso.hermitian_matrix_of_commuting_idempotent | exact GlobalTheory.LocFinIso.hermitian_matrix_of_commuting_idempotent | (intros; apply GlobalTheory.LocFinIso.hermitian_matrix_of_commuting_idempotent <;> assumption)
end _root_.GlobalTheory.T
