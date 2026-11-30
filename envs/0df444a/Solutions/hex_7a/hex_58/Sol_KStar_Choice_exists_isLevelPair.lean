-- Prove2me | solution 1 for KStar.Choice.exists_isLevelPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:45:35.08702+00:00
-- url     : https://prove2.me/submissions/7c683e83-a8db-4b20-8077-52de602d7c65

import Mathlib
import Definitions.hex_f6.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LevelEqThreeFiveIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Choice
namespace KStar.Choice
theorem _root_.solution {N : ℕ} (hN : N ≠ 0) :
    ∃ a b, IsLevelPair N a b ∧ b < 4 * max N 2 := by
  have hM : max N 2 ≠ 0 := by omega
  obtain ⟨a, ha, hMa, haM⟩ := Nat.exists_prime_lt_and_le_two_mul (max N 2) hM
  obtain ⟨b, hb, hab, hba⟩ := Nat.exists_prime_lt_and_le_two_mul a ha.ne_zero
  have h1 : N ≤ max N 2 := le_max_left _ _
  have h2 : 2 ≤ max N 2 := le_max_right _ _
  have hne : b ≠ 2 * a := by
    intro h
    have h2b : 2 ∣ b := ⟨a, h⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hb).1 h2b
    omega
  refine ⟨a, b, ⟨ha, hb, by omega, hab, by omega, ?_, ?_⟩, by omega⟩
  · intro h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h
    omega
  · intro h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h
    omega
end KStar.Choice
