-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.placeWeight_add_eta_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:41:11.117137+00:00
-- url     : https://prove2.me/submissions/61ede786-1a06-4ade-9696-e39683d24812

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_23.hex_64.Thm_P2M_Formalism_MainNotions_TwistedPlaces_b__ge_one_44977f2312f4
import Theorems.hex_81.hex_95.Thm_P2M_Formalism_MainNotions_TwistedPlaces_eta_le_b__834b4fac9864
import Theorems.hex_b7.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_t_le_eta
import Theorems.hex_d5.hex_5a.Thm_Formalism_MainNotions_TwistedPlaces_etaP_le
import Theorems.hex_c4.hex_8b.Thm_Formalism_MainNotions_TwistedPlaces_wB_le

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
theorem _root_.solution (P : ParameterChoice' D L) : wP L + eta₃ L ≤ 9 * L.sc.b' := by
  unfold wP
  have := wB_le L P; have := etaP_le L P; have := eta_le_b' L P; have := t_le_eta L P
  have := b'_ge_one L
  linarith
end Formalism.MainNotions.TwistedPlaces
