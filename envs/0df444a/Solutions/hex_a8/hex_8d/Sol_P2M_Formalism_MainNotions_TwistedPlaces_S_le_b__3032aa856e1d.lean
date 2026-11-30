-- Prove2me | solution 1 for P2M_Formalism_MainNotions_TwistedPlaces_S_le_b__3032aa856e1d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:21:07.337958+00:00
-- url     : https://prove2.me/submissions/c0dcb0e6-47e3-4bf1-974b-e4fc2048cc0d

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_d4.hex_12.Thm_Formalism_MainNotions_TwistedPlaces_k_ge_five
import Theorems.hex_7e.hex_ab.Thm_P2M_Formalism_MainNotions_TwistedPlaces_w___le_b__06c138964c5a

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
variable (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (P : ParameterChoice' D L) : L.Sc ≤ L.sc.b' := by
  have h := P.kS_le
  have hk : (1 : ℝ) ≤ D.R.k := by linarith [k_ge_five D]
  have hw := w''_le_b' L
  nlinarith [L.Sc_pos]
end Formalism.MainNotions.TwistedPlaces
