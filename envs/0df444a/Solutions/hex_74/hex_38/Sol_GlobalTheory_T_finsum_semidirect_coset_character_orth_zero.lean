-- Prove2me | solution 1 for GlobalTheory.T.finsum_semidirect_coset_character_orth_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:20:44.306676+00:00
-- url     : https://prove2.me/submissions/8021f621-f366-4d34-83b3-083a5b0c74c8

import Mathlib
import Definitions.hex_17.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumSemidirectCosetCharacterOrthZero
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_85.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumSemidirectCosetCharacterOrthZeroStatement
import Theorems.hex_45.hex_bf.Thm_GlobalTheory_Shin_finsum_coset_mul_star_eq_zero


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
theorem _root_.solution : ∀ (G Γ : Type) [Group G] [Finite G] [Group Γ] [Fintype Γ] (φ : Γ →* MulAut G) (s : Γ), (Nat.card Γ).Prime → s ≠ 1 → ∀ X Y : G ⋊[φ] Γ → ℂ, IsChar ℂ ℂ X → IsChar ℂ ℂ Y → ∑ᶠ g, X (inl g) * star (Y (inl g)) = 0 → ∑ᶠ g, X (inl g * inr s) * star (Y (inl g * inr s)) = 0 := by
  first | (exact @GlobalTheory.Shin.finsum_coset_mul_star_eq_zero) | (exact GlobalTheory.Shin.finsum_coset_mul_star_eq_zero) | (intros; apply GlobalTheory.Shin.finsum_coset_mul_star_eq_zero <;> assumption)
end _root_.GlobalTheory.T
