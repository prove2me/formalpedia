-- Prove2me | solution 1 for LevelStatements.Ln03.orderOf_u
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:35:11.162592+00:00
-- url     : https://prove2.me/submissions/f9cd2cc7-c8ab-41e1-8cfd-56ecb5ea62ee

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
import Theorems.hex_af.hex_66.Thm_LevelStatements_Ln03_toZModPow_eq_one_iff
import Theorems.hex_1a.hex_0f.Thm_LevelStatements_Ln03_factV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LevelStatements LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
namespace LevelStatements.Ln03
theorem _root_.solution (hl2 : l ≠ 2) (u : ℤ_[l]) (hu : (u - 1).valuation = 1) (s : ℕ) :
    orderOf (PadicInt.toZModPow (s + 1) u) = l ^ s := by
  have hl := (Fact.out : l.Prime)
  have key : ∀ j : ℕ, (PadicInt.toZModPow (s + 1) u) ^ (l ^ j) = 1 ↔ s ≤ j := by
    intro j
    have hv := factV hl2 u hu (l ^ j) (pow_ne_zero _ hl.ne_zero)
    rw [padicValNat.prime_pow] at hv
    have hne : u ^ (l ^ j) - 1 ≠ 0 := by
      intro h
      rw [h, PadicInt.valuation_zero] at hv
      omega
    rw [← map_pow, toZModPow_eq_one_iff _ _ hne, hv]
    omega
  cases s with
  | zero =>
    rw [pow_zero]
    exact orderOf_eq_one_iff.mpr ((pow_one _).symm.trans
      (by simpa only [pow_zero] using (key 0).2 le_rfl))
  | succ n =>
    apply orderOf_eq_prime_pow
    · rw [key]
      omega
    · exact (key (n + 1)).2 le_rfl
end LevelStatements.Ln03
