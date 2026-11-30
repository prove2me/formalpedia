-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.two_Lw_o_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:22.57397+00:00
-- url     : https://prove2.me/submissions/344581eb-ea19-4b19-88b7-3f98bf185c20

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_42.hex_24.Thm_Formalism_MainNotions_TwistedPlaces_log_x_ge_one
import Theorems.hex_aa.hex_c0.Thm_Formalism_MainNotions_TwistedPlaces_Lw_le
import Theorems.hex_4a.hex_87.Thm_Formalism_MainNotions_TwistedPlaces_Lw_pos
import Theorems.hex_57.hex_1f.Thm_Formalism_MainNotions_TwistedPlaces_o_small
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
theorem _root_.solution : 2 * ((D.host.Lw : ℝ) * D.R.o) ≤ L.sc.x ^ L.sc.eps := by
  obtain ⟨ho1, ho⟩ := o_small L hC P hPar hL
  have hLw := Lw_le L hC P hPar hL
  have hLw0 := Lw_pos L hC P hPar hL
  have hlx := log_x_ge_one L hC P hPar hL
  have hB : (D.host.Lw : ℝ) ≤ (C + 3) * (1 + Real.log L.sc.x) := by nlinarith
  have hW : (D.host.Lw : ℝ) ^ 2 ≤ L.sc.x ^ L.sc.eps := by
    refine (pow_le_pow_left₀ hLw0.le hB 2).trans ?_
    rw [mul_pow]; exact hL.lg
  nlinarith [sq_nonneg ((D.host.Lw : ℝ) - 2 * D.R.o)]
end Formalism.MainNotions.TwistedPlaces
