-- Prove2me | solution 1 for GroundTheory.Global.conjOfEmbedding_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:50.113297+00:00
-- url     : https://prove2.me/submissions/ce37cb60-bb7b-4033-8b29-ca6a11d97626

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.ComplexEmbedding
open scoped NumberField.LiesOver ComplexConjugate
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
namespace GroundTheory.Global
theorem _root_.solution {φ ψ : L →+* ℂ}
    (h : ∀ σ : L ≃ₐ[K] L, IsConj φ σ ↔ IsConj ψ σ) :
    conjOfEmbedding (K := K) φ = conjOfEmbedding ψ := by
  by_cases hφ : ∃ σ : L ≃ₐ[K] L, IsConj φ σ
  · obtain ⟨σ, hσ⟩ := hφ
    rw [conjOfEmbedding_eq hσ, conjOfEmbedding_eq ((h σ).1 hσ)]
  · rw [conjOfEmbedding_of_not hφ,
      conjOfEmbedding_of_not fun ⟨σ, hσ⟩ ↦ hφ ⟨σ, (h σ).2 hσ⟩]
end GroundTheory.Global
