-- Prove2me | solution 1 for PI.InfTypeCharW.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:32:22.267438+00:00
-- url     : https://prove2.me/submissions/d9b37897-9240-4e16-a8df-d618ca4fb47f

import Mathlib
import Definitions.hex_c5.hex_ac.Def_Formalism_PeriodIntegrals_InfTypeChar
import Definitions.hex_e0.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfinityTypeCharacter_ExtensionEmbeddingAlgebraMap
import Theorems.hex_04.hex_63.Thm_PI_InfTypeCharW_extensionEmbedding_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.InfTypeCharW
variable {L : Type} [Field L] [NumberField L]
namespace PI.InfTypeCharW
theorem _root_.solution (φ : L →+* ℂ) : ∃ ι : (InfinitePlace.mk φ).Completion →+* ℂ,
    Continuous ι ∧ ∀ k : L, ι (algebraMap L _ k) = φ k := by
  rcases InfinitePlace.embedding_mk_eq φ with h | h
  · refine ⟨InfinitePlace.Completion.extensionEmbedding _,
      (InfinitePlace.Completion.isometry_extensionEmbedding _).continuous, fun k => ?_⟩
    rw [extensionEmbedding_algebraMap, h]
  · refine ⟨(starRingEnd ℂ).comp (InfinitePlace.Completion.extensionEmbedding _),
      Complex.continuous_conj.comp (InfinitePlace.Completion.isometry_extensionEmbedding _).continuous,
      fun k => ?_⟩
    rw [RingHom.comp_apply, extensionEmbedding_algebraMap, h, ComplexEmbedding.conjugate_coe_eq]
    simp
end PI.InfTypeCharW
