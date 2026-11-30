-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.x_le_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:52:17.010725+00:00
-- url     : https://prove2.me/submissions/21dd21ab-5afe-4bc7-92bf-06ab457e76d6

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible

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
theorem _root_.solution : L.sc.x ≤ Ub L C := by
  have hx : (1:ℝ) ≤ L.sc.x := le_trans (by norm_num) hL.x100
  have h2 : (1:ℝ) ≤ Real.exp (L.sc.x ^ (L.sc.eps / 4)) := Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
  have h3 : L.sc.x ^ (1:ℝ) ≤ L.sc.x ^ (C + 2) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  rw [Real.rpow_one] at h3
  have h4 : 0 ≤ L.sc.x ^ (C + 2) := Real.rpow_nonneg (by linarith) _
  unfold Ub
  exact le_trans h3 (le_mul_of_one_le_right h4 h2)
end Formalism.MainNotions.TwistedPlaces
