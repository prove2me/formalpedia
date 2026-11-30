-- Prove2me | solution 1 for P2M_Formalism_MainNotions_TwistedPlaces_Lg_le_b__860562b5681a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:10.361368+00:00
-- url     : https://prove2.me/submissions/6aa6955d-3a18-4270-a3b6-ab1cdefebdd0

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_e5.hex_d3.Thm_Formalism_MainNotions_TwistedPlaces_log_le_x
import Theorems.hex_fd.hex_01.Thm_P2M_Formalism_MainNotions_TwistedPlaces_x_le_b__4b25a85e940d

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
theorem _root_.solution : large₂ L ≤ L.sc.b' := by
  exact (log_le_x L hC P hPar hL).trans (x_le_b' L hC P hPar hL)
end Formalism.MainNotions.TwistedPlaces
