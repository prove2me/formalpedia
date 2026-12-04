-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RestT.exists_fixed_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:06:07.892958+00:00
-- url     : https://prove2.me/submissions/9b96d09e-15ee-4a7f-a480-f2af672decfa

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
import Theorems.hex_73.hex_45.Thm_GlobalTheory_CompanionTheory_RestT_eq_zero_of_hom
import Theorems.hex_79.hex_90.Thm_GlobalTheory_CompanionTheory_RestT_adjoint_intertwine
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RestT
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {A : X → X → (H →L[ℂ] H)}
namespace GlobalTheory.CompanionTheory.RestT
theorem _root_.solution [CompleteSpace H] (hi : IsIsotypic δ ρ) (hδ : IsIrrUnitary δ) (hρ : IsUnitaryRep ρ)
    (K : Subgroup G) {h : H} (h0 : h ≠ 0) (hK : ∀ k ∈ K, ρ k h = h) : ∃ x : X, x ≠ 0 ∧ ∀ k ∈ K, δ k x = x := by
  have := hδ.complete
  obtain ⟨T, hT, x, hx⟩ : ∃ T ∈ homIn δ ρ ⊤, ∃ x, ⟪T x, h⟫_ℂ ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h0 (eq_zero_of_hom hi hn)
  refine ⟨ContinuousLinearMap.adjoint T h, fun e => hx ?_, fun k hk => ?_⟩
  · rw [← ContinuousLinearMap.adjoint_inner_right, e, inner_zero_right]
  · rw [← adjoint_intertwine hδ hρ hT k h, hK k hk]
end GlobalTheory.CompanionTheory.RestT
