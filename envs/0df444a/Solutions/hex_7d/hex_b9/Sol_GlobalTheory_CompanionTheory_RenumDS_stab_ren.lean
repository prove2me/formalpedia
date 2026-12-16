-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RenumDS.stab_ren
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:11:55.198483+00:00
-- url     : https://prove2.me/submissions/5db5f6dc-b630-4434-86be-f52a4dda1312

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
import Definitions.hex_8c.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_ExistsExpUnitary
import Definitions.hex_95.hex_3e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContinuousUnitsRenSymm
import Theorems.hex_3c.hex_0f.Thm_GlobalTheory_CompanionTheory_RenumDS_mem_K
import Theorems.hex_f1.hex_7d.Thm_Formalism_L2_Host_Frame_mem_K
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_f4.hex_0c.Thm_GlobalTheory_CoverModel_IsFormIso_mem_K


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset PI.UpqRep
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RenumDS
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ε ε₁ : Fin n → Bool} {r : Equiv.Perm (Fin n)} {τ τ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.CompanionTheory.RenumDS
theorem _root_.solution (hε : ε₁ = ε ∘ r) (hτ : ∀ g, τ' g = τ (ren r g)) {S : Submodule ℂ H}
    (h : IsKStableOn ε₁ τ S) : IsKStableOn ε τ' S := by
  subst hε
  intro g hg v hv
  rw [hτ]
  exact h _ (mem_K r hg) v hv
end GlobalTheory.CompanionTheory.RenumDS
