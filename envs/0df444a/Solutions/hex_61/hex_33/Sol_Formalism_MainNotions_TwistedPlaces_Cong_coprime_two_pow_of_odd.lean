-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Cong.coprime_two_pow_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:12:27.415474+00:00
-- url     : https://prove2.me/submissions/a0e5b781-8696-445e-8e6a-a9529d0953a6

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe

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
theorem _root_.solution (K : ℕ) (g : ℤ) (hg : Odd g) : IsCoprime ((2:ℤ) ^ K) g := by
  apply IsCoprime.pow_left
  rw [Prime.coprime_iff_not_dvd Int.prime_two, ← even_iff_two_dvd, Int.not_even_iff_odd]
  exact hg
end Formalism.MainNotions.TwistedPlaces.Cong
