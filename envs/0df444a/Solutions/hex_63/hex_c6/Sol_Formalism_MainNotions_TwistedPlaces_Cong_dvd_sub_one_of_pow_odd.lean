-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Cong.dvd_sub_one_of_pow_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:21:30.84503+00:00
-- url     : https://prove2.me/submissions/aeea38b6-66dc-4406-8ce0-eb4d8a80e362

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_TwistedPlaces_Cong_coprime_two_pow_of_odd
import Theorems.hex_72.hex_2b.Thm_Formalism_MainNotions_TwistedPlaces_Cong_geom_sum_even_iff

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
    (h : (2:ℤ) ^ K ∣ x ^ m - 1) : (2:ℤ) ^ K ∣ x - 1 := by
  have hg : Odd (∑ i ∈ Finset.range m, x ^ i) := by
    rw [← Int.not_even_iff_odd, geom_sum_even_iff x hx m, Nat.not_even_iff_odd]; exact hm
  rw [← mul_geom_sum] at h
  exact (coprime_two_pow_of_odd K _ hg).dvd_of_dvd_mul_right h
end Formalism.MainNotions.TwistedPlaces.Cong
