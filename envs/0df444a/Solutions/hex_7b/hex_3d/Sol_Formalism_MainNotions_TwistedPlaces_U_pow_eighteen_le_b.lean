-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.U_pow_eighteen_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:08:33.843392+00:00
-- url     : https://prove2.me/submissions/0df2179d-26bc-4008-9955-9c6d861d922d

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_af.hex_e9.Thm_Formalism_MainNotions_TwistedPlaces_one_le_U
import Theorems.hex_43.hex_99.Thm_Formalism_MainNotions_TwistedPlaces_big_le_b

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
theorem _root_.solution : Ub L C ^ 18 ≤ L.sc.b := by
  have hU : 1 ≤ Ub L C := one_le_U L hC P hPar hL
  have hb := big_le_b L hC P hPar hL
  have hU18 : 0 ≤ Ub L C ^ 18 := by positivity
  have hK : (1:ℝ) ≤ 4 * 10 ^ 6 * (C + 1) ^ 2 := by nlinarith [hC]
  exact le_trans (le_mul_of_one_le_left hU18 hK) hb
end Formalism.MainNotions.TwistedPlaces
