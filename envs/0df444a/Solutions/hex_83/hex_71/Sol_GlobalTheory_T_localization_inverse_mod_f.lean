-- Prove2me | solution 1 for GlobalTheory.T.localization_inverse_mod_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:07:36.747883+00:00
-- url     : https://prove2.me/submissions/032b2611-c459-428e-b719-eec7b02c0194

import Mathlib
import Definitions.hex_74.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramFiberMeasuresUniqueAe
import Mathlib
import Definitions.hex_6e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationInverseModF
import Theorems.hex_4b.hex_b9.Thm_GlobalTheory_unitsMod_away_of_unique_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B D : Type) [CommRing B] [CommRing D] [Algebra B D] (f : B) (P : Ideal B) (Q : Ideal D) (g : D), Q.comap (algebraMap B D) = P → (∀ Q' : Ideal D, Q'.IsPrime → algebraMap B D f ∈ Q' → g ∉ Q' → Q' = Q) → ∀ s : B, s ∉ P → ∃ t : Localization.Away g, algebraMap B (Localization.Away g) s * t - 1 ∈ Ideal.span {algebraMap B (Localization.Away g) f} := by
  first | (exact @GlobalTheory.unitsMod_away_of_unique_prime) | (exact GlobalTheory.unitsMod_away_of_unique_prime) | (intros; apply GlobalTheory.unitsMod_away_of_unique_prime <;> assumption)
end _root_.GlobalTheory.T
