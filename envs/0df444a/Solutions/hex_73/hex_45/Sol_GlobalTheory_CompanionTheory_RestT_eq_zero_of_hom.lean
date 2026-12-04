-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RestT.eq_zero_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:25:03.932302+00:00
-- url     : https://prove2.me/submissions/a91d2b6b-2090-4f39-808b-7b6043c2bc02

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
import Theorems.hex_42.hex_b0.Thm_GlobalTheory_AutMult_isoPart_le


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
theorem _root_.solution [CompleteSpace H] (hi : IsIsotypic δ ρ) {v : H}
    (h : ∀ T ∈ homIn δ ρ ⊤, ∀ x, ⟪T x, v⟫_ℂ = 0) : v = 0 := by
  have hle : isoPart δ ρ ⊤ ≤ (ℂ ∙ v)ᗮ :=
    isoPart_le (Submodule.isClosed_orthogonal _) fun T hT x =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.2 (h T hT x)
  have hv : v ∈ (ℂ ∙ v)ᗮ := hle (by rw [show isoPart δ ρ ⊤ = ⊤ from hi]; exact Submodule.mem_top)
  exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_left.1 hv)
end GlobalTheory.CompanionTheory.RestT
