-- Prove2me | solution 1 for GlobalTheory.T.mahlerJetCoefficient_of_family_zero_off_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:38:49.512942+00:00
-- url     : https://prove2.me/submissions/9ad72f41-7153-4696-b3c1-96c6aac77d97

import Mathlib
import Definitions.hex_9e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientOfFamilyZeroOffEmbedding
import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_2c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientOfFamilyZeroOffEmbeddingStatement
import Theorems.hex_ab.hex_29.Thm_GlobalTheory_MomEmbed_mahler_embed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (κ ι' : Type) [Fintype κ] [Fintype ι'] (e : κ ↪ ι') (w : κ → V) (u : ι' → V) (G : V → ℂ), ContDiff ℂ ⊤ G → (∀ i, u (e i) = w i) → (∀ p, p ∉ Set.range e → u p = 0) → (∀ k : ι' → ℕ, (∃ p, p ∉ Set.range e ∧ k p ≠ 0) → GlobalTheory.MomN.mahler u G k = 0) ∧ (∀ k : ι' → ℕ, (∀ p, p ∉ Set.range e → k p = 0) → GlobalTheory.MomN.mahler u G k = GlobalTheory.MomN.mahler w G (fun i => k (e i))) := by
  first | exact @GlobalTheory.MomEmbed.mahler_embed | exact GlobalTheory.MomEmbed.mahler_embed | (intros; apply GlobalTheory.MomEmbed.mahler_embed <;> assumption)
end _root_.GlobalTheory.T
