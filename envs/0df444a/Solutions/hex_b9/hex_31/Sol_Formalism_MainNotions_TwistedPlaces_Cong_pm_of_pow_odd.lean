-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Cong.pm_of_pow_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:49.730164+00:00
-- url     : https://prove2.me/submissions/c7254b0b-fdf5-4ca0-ba34-43d1267d40cd

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_63.hex_c6.Thm_Formalism_MainNotions_TwistedPlaces_Cong_dvd_sub_one_of_pow_odd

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
theorem _root_.solution (K : ℕ) (x : ℤ) (hx : Odd x) (m : ℕ) (hm : Odd m)
    (h : (2:ℤ) ^ K ∣ x ^ m - 1 ∨ (2:ℤ) ^ K ∣ x ^ m + 1) :
    (2:ℤ) ^ K ∣ x - 1 ∨ (2:ℤ) ^ K ∣ x + 1 := by
  rcases h with h | h
  · exact Or.inl (dvd_sub_one_of_pow_odd K x hx m hm h)
  · right
    have h' : (2:ℤ) ^ K ∣ (-x) ^ m - 1 := by
      rw [hm.neg_pow]
      have e : -x ^ m - 1 = -(x ^ m + 1) := by ring
      rw [e, dvd_neg]; exact h
    have := dvd_sub_one_of_pow_odd K (-x) hx.neg m hm h'
    have e : -x - 1 = -(x + 1) := by ring
    rwa [e, dvd_neg] at this
end Formalism.MainNotions.TwistedPlaces.Cong
