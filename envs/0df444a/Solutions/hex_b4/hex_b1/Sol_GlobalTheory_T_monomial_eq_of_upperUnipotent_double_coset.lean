-- Prove2me | solution 1 for GlobalTheory.T.monomial_eq_of_upperUnipotent_double_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:17:41.3648+00:00
-- url     : https://prove2.me/submissions/65d41550-a1f0-4147-95b6-67d2fa8efbc3

import Mathlib
import Definitions.hex_e0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialEqOfUpperUnipotentDoubleCoset
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_99.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialEqOfUpperUnipotentDoubleCosetStatement
import Theorems.hex_98.hex_80.Thm_GlobalTheory_BadShare_monomial_eq_of_unipotent_double_coset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∀ (w w' u u' : GG g N), (∃ σ : Equiv.Perm (Fin N), ∀ a b, w.val a b ≠ 0 → a = σ b) → (∃ σ : Equiv.Perm (Fin N), ∀ a b, w'.val a b ≠ 0 → a = σ b) → IsUp g N u → IsUp g N u' → u * w = w' * u' → w = w' := by
  first | exact @GlobalTheory.BadShare.monomial_eq_of_unipotent_double_coset | exact GlobalTheory.BadShare.monomial_eq_of_unipotent_double_coset | (intros; apply GlobalTheory.BadShare.monomial_eq_of_unipotent_double_coset <;> assumption)
end _root_.GlobalTheory.T
