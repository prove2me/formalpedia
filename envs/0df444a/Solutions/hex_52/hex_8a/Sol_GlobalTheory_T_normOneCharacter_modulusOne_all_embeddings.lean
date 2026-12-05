-- Prove2me | solution 1 for GlobalTheory.T.normOneCharacter_modulusOne_all_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:32:55.792358+00:00
-- url     : https://prove2.me/submissions/ae6e5c2e-69c2-432a-b2b6-c79f96e0c945

import Mathlib
import Definitions.hex_a6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterModulusOneAllEmbeddings
import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_38.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterModulusOneAllEmbeddingsStatement
import Theorems.hex_cc.hex_8f.Thm_GlobalTheory_CharModOne_mod1All_of_isChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (χ : TaylorLogMetric.IdE D → ℂ), TaylorLogMetric.IsChi D χ → ∀ 𝔞 : TaylorLogMetric.IdE D, TaylorLogMetric.N1 D 𝔞 → StandardLatticesGL3.Mod1All (χ 𝔞) := by
  first | exact @GlobalTheory.CharModOne.mod1All_of_isChi | exact GlobalTheory.CharModOne.mod1All_of_isChi | (intros; apply GlobalTheory.CharModOne.mod1All_of_isChi <;> assumption)
