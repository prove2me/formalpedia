-- Prove2me | solution 1 for GlobalTheory.CharModOne.cj_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:48:20.285509+00:00
-- url     : https://prove2.me/submissions/c1cf55c6-0e4d-4890-a6c6-d40cf444ecf6

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_a6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterModulusOneAllEmbeddings
import Theorems.hex_d5.hex_f4.Thm_GlobalTheory_CharModOne_cj_mono
import Theorems.hex_b9.hex_6a.Thm_GlobalTheory_CharModOne_cj_cj
import Theorems.hex_93.hex_fe.Thm_GlobalTheory_CharModOne_span_le_cj_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.CharModOne
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CharModOne
theorem _root_.solution (σ : E ≃ₐ[ℚ] E) (hσ : ∀ x, σ (σ x) = x) (a : E) :
    cj σ (Submodule.span (𝓞 E) {a}) = Submodule.span (𝓞 E) {σ a} := by
  refine le_antisymm ?_ (span_le_cj_span σ hσ a)
  have h := cj_mono σ (span_le_cj_span σ hσ (σ a))
  rwa [cj_cj σ hσ, hσ] at h
end GlobalTheory.CharModOne
