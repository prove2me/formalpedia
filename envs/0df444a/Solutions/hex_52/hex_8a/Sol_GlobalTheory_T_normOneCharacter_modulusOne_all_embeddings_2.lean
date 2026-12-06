-- Prove2me | solution 2 for GlobalTheory.T.normOneCharacter_modulusOne_all_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:00:53.192485+00:00
-- url     : https://prove2.me/submissions/aa12d3db-152c-44f5-9861-718600c27209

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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (χ : TaylorLogMetric.IdE D → ℂ), TaylorLogMetric.IsChi D χ → ∀ 𝔞 : TaylorLogMetric.IdE D, TaylorLogMetric.N1 D 𝔞 → StandardLatticesGL3.Mod1All (χ 𝔞) := by
  first | exact @GlobalTheory.CharModOne.mod1All_of_isChi | exact GlobalTheory.CharModOne.mod1All_of_isChi | (intros; apply GlobalTheory.CharModOne.mod1All_of_isChi <;> assumption)
end _root_.GlobalTheory.T
