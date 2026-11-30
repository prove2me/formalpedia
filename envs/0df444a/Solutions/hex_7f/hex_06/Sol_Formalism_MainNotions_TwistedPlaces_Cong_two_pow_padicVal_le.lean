-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Cong.two_pow_padicVal_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:35:04.050257+00:00
-- url     : https://prove2.me/submissions/6afb3d62-776c-4d82-91ea-931771b1c9cd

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
theorem _root_.solution (o : ℕ) (ho : 0 < o) : 2 ^ padicValNat 2 o ≤ o := by
  exact Nat.le_of_dvd ho pow_padicValNat_dvd
end Formalism.MainNotions.TwistedPlaces.Cong
