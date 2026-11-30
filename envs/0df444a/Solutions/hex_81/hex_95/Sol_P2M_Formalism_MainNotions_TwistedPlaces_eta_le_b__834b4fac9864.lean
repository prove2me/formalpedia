-- Prove2me | solution 1 for P2M_Formalism_MainNotions_TwistedPlaces_eta_le_b__834b4fac9864
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:21:07.979461+00:00
-- url     : https://prove2.me/submissions/45679f2e-9f12-45b7-9306-a46fa2414122

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_7d.hex_b6.Thm_Formalism_MainNotions_TwistedPlaces_t_ge_one
import Theorems.hex_7e.hex_ab.Thm_P2M_Formalism_MainNotions_TwistedPlaces_w___le_b__06c138964c5a
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (P : ParameterChoice' D L) : L.etaSz ≤ L.sc.b' := by
  have h := P.teta
  have ht := t_ge_one D
  have hx := L.sc.one_lt_alt
  have hw := w''_le_b' L
  have hw0 := w''_nonneg L
  have : L.etaSz ≤ L.sc.w'' D.R.n / L.sc.x := by nlinarith [L.etaSz_pos]
  have : L.sc.w'' D.R.n / L.sc.x ≤ L.sc.w'' D.R.n := div_le_self hw0 hx.le
  linarith
end Formalism.MainNotions.TwistedPlaces
