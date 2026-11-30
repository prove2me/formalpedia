-- Prove2me | solution 1 for GlobalTheory.T.twisted_restricted_character_in_isotypic_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:20:40.710979+00:00
-- url     : https://prove2.me/submissions/440a4db3-1403-423b-af31-f527eccc18e0

import Mathlib
import Definitions.hex_e6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRestrictedCharacterInIsotypicPart
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_04.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRestrictedCharacterInIsotypicPartStatement
import Theorems.hex_c0.hex_25.Thm_GlobalTheory_Shin_kills_twist_of_pair_ne_zero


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
theorem _root_.solution : ∀ (G Γ : Type) [Group G] [Finite G] [Group Γ] [Fintype Γ] (φ : Γ →* MulAut G) (s : Γ), ∀ (χ : G ⋊[φ] Γ → ℂ) (Y : G → ℂ), IsChar ℂ ℂ χ → IsIrrChar ℂ ℂ (fun g => χ (inl g)) → IsChar ℂ ℂ Y → ∑ᶠ g, χ (inl g) * star (Y g) ≠ 0 → Kills (fun δ => χ (inl δ * inr s)) Y := by
  first | (exact @GlobalTheory.Shin.kills_twist_of_pair_ne_zero) | (exact GlobalTheory.Shin.kills_twist_of_pair_ne_zero) | (intros; apply GlobalTheory.Shin.kills_twist_of_pair_ne_zero  <;> assumption)
end _root_.GlobalTheory.T
