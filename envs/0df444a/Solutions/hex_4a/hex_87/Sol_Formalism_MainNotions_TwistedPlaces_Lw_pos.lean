-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Lw_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:50:15.318986+00:00
-- url     : https://prove2.me/submissions/afd4f3ee-0168-497b-a304-ecc1e9d7ffc1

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
theorem _root_.solution : (0 : ℝ) < D.host.Lw := by
  have := L.weightLength_ge_depth
  have : (20 : ℕ) ≤ D.host.Lw := by omega
  have : (20 : ℝ) ≤ D.host.Lw := by exact_mod_cast this
  linarith
end Formalism.MainNotions.TwistedPlaces
