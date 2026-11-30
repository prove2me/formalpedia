-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Cong.pm_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:42:17.964896+00:00
-- url     : https://prove2.me/submissions/057dff4f-98ea-40c4-b607-e52ebee4111f

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_b9.hex_31.Thm_Formalism_MainNotions_TwistedPlaces_Cong_pm_of_pow_odd
import Theorems.hex_f7.hex_6c.Thm_Formalism_MainNotions_TwistedPlaces_Cong_pm_of_two_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Cong
namespace Formalism.MainNotions.TwistedPlaces.Cong
theorem _root_.solution (K : ℕ) (x : ℤ) (hx : Odd x) (o : ℕ) (ho : 0 < o)
    (h : (2:ℤ) ^ K ∣ x ^ o - 1 ∨ (2:ℤ) ^ K ∣ x ^ o + 1) :
    (2:ℤ) ^ (K - padicValNat 2 o) ∣ x - 1 ∨ (2:ℤ) ^ (K - padicValNat 2 o) ∣ x + 1 := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ho.ne'
  have hv : padicValNat 2 (2 ^ a * m) = a := by
    rw [padicValNat.mul (by positivity) hm.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]), add_zero]
  rw [hv]
  apply pm_of_two_pow a K x hx
  rw [pow_mul] at h
  exact pm_of_pow_odd K _ hx.pow m hm h
end Formalism.MainNotions.TwistedPlaces.Cong
