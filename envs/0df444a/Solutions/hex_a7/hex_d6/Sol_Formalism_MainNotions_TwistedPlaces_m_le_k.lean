-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.m_le_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:53:12.245221+00:00
-- url     : https://prove2.me/submissions/f556cacf-272c-49cd-8de7-e2f4d2f2a3f2

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_86.hex_49.Thm_Formalism_MainNotions_TwistedPlaces_m_le_f
import Theorems.hex_13.hex_cc.Thm_Formalism_MainNotions_TwistedPlaces_f_le_k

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
theorem _root_.solution : (D.R.m : ℝ) ≤ D.R.k := by
  exact (m_le_f D).trans (f_le_k D)
end Formalism.MainNotions.TwistedPlaces
