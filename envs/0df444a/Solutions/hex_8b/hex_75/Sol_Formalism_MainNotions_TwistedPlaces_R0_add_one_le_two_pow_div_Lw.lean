-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.R0_add_one_le_two_pow_div_Lw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:17:20.368436+00:00
-- url     : https://prove2.me/submissions/1e7c45fd-5e81-446e-b8d1-674dd8981d34

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_4a.hex_87.Thm_Formalism_MainNotions_TwistedPlaces_Lw_pos
import Theorems.hex_2b.hex_9d.Thm_Formalism_MainNotions_TwistedPlaces_three_le_R_zero
import Theorems.hex_9f.hex_c9.Thm_Formalism_MainNotions_TwistedPlaces_n_eq_R_zero_mul_x_pow
import Theorems.hex_57.hex_1f.Thm_Formalism_MainNotions_TwistedPlaces_o_small
import Theorems.hex_9f.hex_2e.Thm_Formalism_MainNotions_TwistedPlaces_two_Lw_o_le
import Theorems.hex_c2.hex_94.Thm_Formalism_MainNotions_TwistedPlaces_n_le_o_mul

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
theorem _root_.solution : LevelStarExponents.R0 L + 1 ≤ ((2 ^ D.R.e : ℕ) : ℝ) / D.host.Lw := by
  have hLw0 := Lw_pos L hC P hPar hL
  have hR := three_le_R_zero L hC P hPar hL
  obtain ⟨ho1, -⟩ := o_small L hC P hPar hL
  have h2 := two_Lw_o_le L hC P hPar hL
  have hn := n_le_o_mul L hC P hPar hL
  rw [n_eq_R_zero_mul_x_pow L hC P hPar hL] at hn
  rw [le_div_iff₀ hLw0]
  have h3 : LevelStarExponents.R0 L * (2 * ((D.host.Lw : ℝ) * D.R.o)) ≤ D.R.o * ((2 ^ D.R.e : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left h2 (by linarith)).trans hn
  have h4 : D.R.o * (2 * LevelStarExponents.R0 L * D.host.Lw) ≤ D.R.o * ((2 ^ D.R.e : ℕ) : ℝ) := by linarith
  have h5 := le_of_mul_le_mul_left h4 (by linarith)
  nlinarith
end Formalism.MainNotions.TwistedPlaces
