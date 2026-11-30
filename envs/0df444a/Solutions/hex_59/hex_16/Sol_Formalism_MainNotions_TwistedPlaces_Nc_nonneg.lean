-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Nc_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:51:38.668003+00:00
-- url     : https://prove2.me/submissions/c04eba03-059c-4f6f-9b94-4d89b3d0677a

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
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
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : 0 ≤ L.Nc := by
  have hx0 : (0:ℝ) < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  show 0 ≤ (D.host.T2.card : ℝ) * D.R.k * Real.exp (L.sc.x ^ L.sc.eps) * L.sc.x ^ L.sc.eps /
    ((D.R.n : ℝ) * ((D.R.n : ℝ) * L.sc.x ^ (-L.sc.eps)))
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (Real.rpow_nonneg hx0.le _)
  · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _))
end Formalism.MainNotions.TwistedPlaces
