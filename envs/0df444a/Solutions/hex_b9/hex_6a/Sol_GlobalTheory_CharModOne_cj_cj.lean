-- Prove2me | solution 1 for GlobalTheory.CharModOne.cj_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:22:24.685285+00:00
-- url     : https://prove2.me/submissions/7b28725a-0416-4fb2-ae91-da574b7730ab

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_a6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterModulusOneAllEmbeddings
import Theorems.hex_92.hex_fb.Thm_GlobalTheory_CharModOne_mem_cj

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
theorem _root_.solution (σ : E ≃ₐ[ℚ] E) (hσ : ∀ x, σ (σ x) = x) (M : Submodule (𝓞 E) E) : cj σ (cj σ M) = M := by
  ext x; rw [mem_cj, mem_cj, hσ]
end GlobalTheory.CharModOne
