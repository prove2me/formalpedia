-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.log_lStar_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:06:58.012114+00:00
-- url     : https://prove2.me/submissions/a7295087-e2a2-4565-b3a0-db424bf37f0c

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_8b.hex_a7.Thm_Formalism_MainNotions_TwistedPlaces_b_eq
import Theorems.hex_d3.hex_2d.Thm_Formalism_MainNotions_TwistedPlaces_lStar_pos
import Theorems.hex_f4.hex_23.Thm_Formalism_MainNotions_TwistedPlaces_lStar_le_b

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
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : Real.log (lStar L) ≤ large₂ L := by
  have h := Real.log_le_log (lStar_pos L) (lStar_le_b L)
  rw [b_eq, Real.log_exp] at h
  exact h
end Formalism.MainNotions.TwistedPlaces
