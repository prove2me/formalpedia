-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_nonempty_cmType_7515b62b778b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:55:34.667126+00:00
-- url     : https://prove2.me/submissions/5faa3667-0387-4907-b960-7a3d6158d168

import Mathlib
import Definitions.hex_34.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StIsotropicRank
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Definitions.hex_8f.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PIsotropicRank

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
open NumberField
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank
namespace GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank
theorem _root_.solution {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
    (A : HermDatum Em Ψ N j) : Nonempty Ψ := by
  obtain ⟨σ⟩ : Nonempty (Em →+* ℂ) := inferInstance
  by_cases h : ∃ τ, A.emb τ = σ
  · exact ⟨h.choose⟩
  · obtain ⟨τ, _⟩ := not_not.mp (mt (A.cmType σ).mpr h)
    exact ⟨τ⟩
end GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank
