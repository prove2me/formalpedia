-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.n_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:52:41.567238+00:00
-- url     : https://prove2.me/submissions/e665a393-ad59-4255-b7fa-1d7fd6d745b0

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_86.hex_49.Thm_Formalism_MainNotions_TwistedPlaces_m_le_f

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
theorem _root_.solution : (1 : ℝ) ≤ D.R.n := by
  have h1 := D.R.two_le_m
  have h2 := D.R.m_le_f
  have h' : 1 ≤ D.R.n := by
    unfold Formalism.BasicNotions.Ranks.n
    omega
  exact_mod_cast h'
end Formalism.MainNotions.TwistedPlaces
