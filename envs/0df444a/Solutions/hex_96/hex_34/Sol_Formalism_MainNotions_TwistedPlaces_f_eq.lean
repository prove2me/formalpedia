-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.f_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:44:11.958559+00:00
-- url     : https://prove2.me/submissions/08f9bee2-1781-452b-bfa7-16f11869e0fe

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
variable (D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : (D.R.f : ℝ) = 2 * D.R.n := by
  have h' : D.R.f = 2 * D.R.n := by
    unfold Formalism.BasicNotions.Ranks.f
    rfl
  rw [h']
  push_cast
  ring
end Formalism.MainNotions.TwistedPlaces
