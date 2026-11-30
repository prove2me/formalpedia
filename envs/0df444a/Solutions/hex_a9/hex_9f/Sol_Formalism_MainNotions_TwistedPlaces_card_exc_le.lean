-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.card_exc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:45:23.093134+00:00
-- url     : https://prove2.me/submissions/17100ca2-6b5d-451f-bbb3-ad02fcfdc601

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_af.hex_e9.Thm_Formalism_MainNotions_TwistedPlaces_one_le_U
import Theorems.hex_af.hex_5f.Thm_Formalism_MainNotions_TwistedPlaces_eta_le_U
import Theorems.hex_db.hex_76.Thm_Formalism_MainNotions_TwistedPlaces_S_le_U
import Theorems.hex_1b.hex_f2.Thm_Formalism_MainNotions_TwistedPlaces_ranks_le_U
import Theorems.hex_47.hex_89.Thm_Formalism_MainNotions_TwistedPlaces_Den_le_U
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_44.hex_b2.Thm_Formalism_MainNotions_TwistedPlaces_b_div_lStar
import Theorems.hex_d3.hex_2d.Thm_Formalism_MainNotions_TwistedPlaces_lStar_pos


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
theorem _root_.solution (tb : Tab L) (hE : LargePrimeLengthVanishing L tb) : (tb.exc.card : ℝ) ≤ 388 * Ub L C ^ 8 := by
  have h := hE.2
  obtain ⟨hn, -, ht, -, -, -, -, -⟩ := ranks_le_U L hC P hPar hL
  have hU1 := one_le_U L hC P hPar hL
  set U := Ub L C
  have hTT : (D.host.TT.card : ℝ) ≤ 2 * U := by
    have h1 := P.TT_card_le
    have : LevelStarExponents.Nstar L ≤ 2 * D.R.n := by
      unfold LevelStarExponents.Nstar Scale.delta1
      have : L.sc.x ^ (-(L.sc.eps / 8)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos L.sc.one_lt_alt.le (by linarith [L.sc.eps_pos])
      have : (0 : ℝ) ≤ D.R.n := by positivity
      nlinarith
    linarith
  have hb8 : 8 * L.sc.b / lStar L ≤ 80 * U ^ 7 := by
    have := b_div_lStar L
    have := Den_le_U L hC P hPar hL
    rw [mul_div_assoc]; linarith
  have hS := S_le_U L hC P hPar hL
  have he := eta_le_U L hC P hPar hL
  have h7 : U ≤ U ^ 7 := by
    calc U = U ^ 1 := (pow_one U).symm
      _ ≤ U ^ 7 := pow_le_pow_right₀ hU1 (by norm_num)
  have h71 : (1 : ℝ) ≤ U ^ 7 := one_le_pow₀ hU1
  have hA : (D.host.TT.card : ℝ) + 2 ≤ 4 * U := by linarith
  have hB : L.Sc + 3 * L.etaSz + D.R.t + 8 * L.sc.b / lStar L + 9 ≤ 97 * U ^ 7 := by linarith
  have hB0 : 0 ≤ L.Sc + 3 * L.etaSz + D.R.t + 8 * L.sc.b / lStar L + 9 := by
    have := L.Sc_pos; have := L.etaSz_pos
    have : 0 ≤ 8 * L.sc.b / lStar L := div_nonneg (by linarith [one_le_b L]) (lStar_pos L).le
    have : (0 : ℝ) ≤ D.R.t := by positivity
    linarith
  calc (tb.exc.card : ℝ) ≤ ((D.host.TT.card : ℝ) + 2) * (L.Sc + 3 * L.etaSz + D.R.t + 8 * L.sc.b / lStar L + 9) := h
    _ ≤ (4 * U) * (97 * U ^ 7) := mul_le_mul hA hB hB0 (by linarith)
    _ = 388 * U ^ 8 := by ring
end Formalism.MainNotions.TwistedPlaces
