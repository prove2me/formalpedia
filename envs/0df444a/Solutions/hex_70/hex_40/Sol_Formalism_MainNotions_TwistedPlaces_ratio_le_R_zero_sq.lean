-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.ratio_le_R_zero_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:43:10.126418+00:00
-- url     : https://prove2.me/submissions/7a0d68e3-6cc2-4354-b48d-efe93a9285ef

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
theorem _root_.solution : (D.R.k : ℝ) / D.R.m ≤ LevelStarExponents.R0 L ^ 2 := by
  have h := P.radius_ge_sqrt_ratio
  have h0 : 0 ≤ (D.R.k : ℝ) / D.R.m := by positivity
  have := Real.sq_sqrt h0
  have hs := Real.sqrt_nonneg ((D.R.k : ℝ) / D.R.m)
  nlinarith
end Formalism.MainNotions.TwistedPlaces
