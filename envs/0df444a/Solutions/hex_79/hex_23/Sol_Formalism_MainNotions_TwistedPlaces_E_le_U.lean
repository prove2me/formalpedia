-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.E_le_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:51:35.745081+00:00
-- url     : https://prove2.me/submissions/3fe4d0e1-6b16-40a5-b5da-5cea27206307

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
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : Real.exp (L.sc.x ^ (L.sc.eps / 4)) ≤ Ub L C := by
  have hx : (1:ℝ) ≤ L.sc.x := le_trans (by norm_num) hL.x100
  have h1 : (1:ℝ) ≤ L.sc.x ^ (C + 2) := Real.one_le_rpow hx (by linarith)
  unfold Ub
  exact le_mul_of_one_le_left (Real.exp_pos _).le h1
end Formalism.MainNotions.TwistedPlaces
