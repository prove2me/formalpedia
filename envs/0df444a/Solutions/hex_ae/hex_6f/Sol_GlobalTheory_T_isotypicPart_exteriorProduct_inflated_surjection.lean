-- Prove2me | solution 1 for GlobalTheory.T.isotypicPart_exteriorProduct_inflated_surjection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:12:24.332009+00:00
-- url     : https://prove2.me/submissions/b72774a5-fc87-4396-8270-948900130e76

import Mathlib
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotypicPartExteriorProductInflatedSurjection
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_61.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotypicPartExteriorProductInflatedSurjectionStatement
import Theorems.hex_36.hex_b6.Thm_GlobalTheory_Shin_kills_prod_comp_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P G₁ G₂ : Type) [Group P] [Finite P] [Group G₁] [Group G₂] (π : P →* G₁ × G₂), Function.Surjective π → ∀ (φ₁ Y₁ : G₁ → ℂ) (φ₂ Y₂ : G₂ → ℂ), IsChar ℂ ℂ Y₁ → IsChar ℂ ℂ Y₂ → Kills φ₁ Y₁ → Kills φ₂ Y₂ → Kills (fun p => φ₁ (π p).1 * φ₂ (π p).2) (fun p => Y₁ (π p).1 * Y₂ (π p).2) := by
  first | (exact @GlobalTheory.Shin.kills_prod_comp_surj) | (exact GlobalTheory.Shin.kills_prod_comp_surj) | (intros; apply GlobalTheory.Shin.kills_prod_comp_surj <;> assumption)
end _root_.GlobalTheory.T
