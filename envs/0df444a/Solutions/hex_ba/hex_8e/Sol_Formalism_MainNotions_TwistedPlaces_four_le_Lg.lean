-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.four_le_Lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:44:14.417717+00:00
-- url     : https://prove2.me/submissions/ff194f8d-fe78-4f1e-9b36-71de45b0b093

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow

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
theorem _root_.solution : 4 ≤ large₂ L := by
  have hx := hL.x100
  have hlg := hL.lg
  have hl0 : 0 ≤ Real.log L.sc.x := Real.log_nonneg (by linarith)
  have ha : 9 ≤ (C + 3) ^ 2 := by nlinarith
  have hb : 1 ≤ (1 + Real.log L.sc.x) ^ 2 := by nlinarith
  have h9 : 9 ≤ (C + 3) ^ 2 * (1 + Real.log L.sc.x) ^ 2 := by
    nlinarith [mul_le_mul ha hb (by norm_num) (by positivity)]
  show 4 ≤ L.sc.x ^ L.sc.eps
  linarith
end Formalism.MainNotions.TwistedPlaces
