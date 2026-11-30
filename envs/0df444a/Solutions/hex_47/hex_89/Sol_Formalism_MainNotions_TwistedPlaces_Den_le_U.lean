-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Den_le_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:24:44.344512+00:00
-- url     : https://prove2.me/submissions/66c39717-24b1-4e7c-9be3-bc46b0b87088

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_af.hex_e9.Thm_Formalism_MainNotions_TwistedPlaces_one_le_U
import Theorems.hex_65.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_x_le_U
import Theorems.hex_db.hex_76.Thm_Formalism_MainNotions_TwistedPlaces_S_le_U
import Theorems.hex_1b.hex_f2.Thm_Formalism_MainNotions_TwistedPlaces_ranks_le_U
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
theorem _root_.solution : Den L ≤ 10 * Ub L C ^ 7 := by
  obtain ⟨hn, hk, ht, -, -, -, hNt, -⟩ := ranks_le_U L hC P hPar hL
  have hS := S_le_U L hC P hPar hL
  have hU1 := one_le_U L hC P hPar hL
  have hxU := x_le_U L hC P hPar hL
  have hx1 : (1:ℝ) ≤ L.sc.x := le_trans (by norm_num) hL.x100
  have hLg : large₂ L ≤ Ub L C := by
    have h : L.sc.x ^ L.sc.eps ≤ L.sc.x ^ (1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [L.sc.eps_lt])
    rw [Real.rpow_one] at h
    exact le_trans h hxU
  have hLg0 : 0 ≤ large₂ L := by
    show 0 ≤ L.sc.x ^ L.sc.eps
    exact Real.rpow_nonneg (by linarith) _
  have hS0 : 0 ≤ L.Sc := L.Sc_pos.le
  have hU0 : (0:ℝ) ≤ Ub L C := by linarith
  have ht0 : (0:ℝ) ≤ D.R.t := by positivity
  have hB0 : 0 ≤ L.Sc + D.R.t + large₂ L := by linarith
  have hA : (D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * ((D.R.N D.R.m : ℝ) + D.R.t) * large₂ L ^ 2 ≤
      Ub L C * Ub L C ^ 2 * (4 * Ub L C ^ 2) * Ub L C ^ 2 := by
    gcongr <;> first | assumption | positivity | linarith
  have hB : (D.R.k : ℝ) * (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + large₂ L) ≤
      Ub L C * Ub L C ^ 2 * (4 * Ub L C + Ub L C + Ub L C) := by
    gcongr <;> first | assumption | positivity | linarith
  have h47 : Ub L C ^ 4 ≤ Ub L C ^ 7 := pow_le_pow_right₀ hU1 (by norm_num)
  unfold Den
  nlinarith
end Formalism.MainNotions.TwistedPlaces
