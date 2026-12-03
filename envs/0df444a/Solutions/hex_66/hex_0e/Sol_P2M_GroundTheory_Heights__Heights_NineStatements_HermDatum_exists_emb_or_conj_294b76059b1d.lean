-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_exists_emb_or_conj_294b76059b1d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T21:31:11.479362+00:00
-- url     : https://prove2.me/submissions/ce773e57-f510-4027-b4a6-c882b484ffab

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_85.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_LinearIndependentReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace HermDatum
theorem _root_.solution (A : HermDatum Em Ψ N j) (σ : Em →+* ℂ) :
    ∃ τ, A.emb τ = σ ∨ (starRingEnd ℂ).comp (A.emb τ) = σ := by
  by_cases h : ∃ τ, A.emb τ = σ
  · obtain ⟨τ, hτ⟩ := h
    exact ⟨τ, Or.inl hτ⟩
  · have h' : ∃ τ, A.emb τ = (starRingEnd ℂ).comp σ := by
      by_contra h''
      exact h ((A.cmType σ).2 h'')
    obtain ⟨τ, hτ⟩ := h'
    refine ⟨τ, Or.inr ?_⟩
    rw [hτ]
    ext x
    simp
end HermDatum
end GroundTheory.Heights₂.Heights.NineStatements
