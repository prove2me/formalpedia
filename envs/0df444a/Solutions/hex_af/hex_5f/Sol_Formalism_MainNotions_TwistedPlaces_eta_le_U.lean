-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.eta_le_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:02:18.014057+00:00
-- url     : https://prove2.me/submissions/c1fe41fc-6fdd-455d-92ec-5642f9cd6445

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_79.hex_23.Thm_Formalism_MainNotions_TwistedPlaces_E_le_U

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
theorem _root_.solution : L.etaSz ≤ Ub L C := by
  have h := P.logeta
  have := Real.exp_log L.etaSz_pos
  have : L.etaSz ≤ Real.exp (L.sc.x ^ (L.sc.eps / 4)) := by
    rw [← Real.exp_log L.etaSz_pos]; exact Real.exp_le_exp.2 h
  exact this.trans (E_le_U L hC P hPar hL)
end Formalism.MainNotions.TwistedPlaces
