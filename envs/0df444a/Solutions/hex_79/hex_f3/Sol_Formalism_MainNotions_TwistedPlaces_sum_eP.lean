-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.sum_eP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:14:19.830324+00:00
-- url     : https://prove2.me/submissions/bcdb9120-48ff-43cc-8db2-02bdf86261ec

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_8b.hex_a7.Thm_Formalism_MainNotions_TwistedPlaces_b_eq
import Theorems.hex_9d.hex_c6.Thm_Formalism_MainNotions_TwistedPlaces_lStar_le
import Theorems.hex_47.hex_6c.Thm_Formalism_MainNotions_TwistedPlaces_log_lStar_le
import Theorems.hex_00.hex_64.Thm_Formalism_MainNotions_TwistedPlaces_seven_lt_lStar
import Theorems.hex_16.hex_b0.Thm_Formalism_MainNotions_TwistedPlaces_hB_le
import Theorems.hex_7c.hex_56.Thm_Formalism_MainNotions_TwistedPlaces_card_le_of_le
import Theorems.hex_03.hex_34.Thm_Formalism_MainNotions_TwistedPlaces_Sums_sum_log_div_le
import Theorems.hex_3b.hex_a7.Thm_Formalism_MainNotions_TwistedPlaces_Sums_sum_log_le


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
theorem _root_.solution (T : Finset ℕ) (hT : ∀ l ∈ T, 1 ≤ l ∧ (l : ℝ) ≤ lStar L) :
    ∑ l ∈ T, (Real.log l + hB L * (Real.log l / l) + Real.log (hB L)) ≤ 11 * L.sc.b * large₂ L ^ 2 := by
  have hls := seven_lt_lStar L P
  have hfil : T.filter (fun l : ℕ => 1 ≤ l ∧ (l : ℝ) ≤ lStar L) = T :=
    Finset.filter_true_of_mem (fun l hl => hT l hl)
  have h1 := Sums.sum_log_le T (lStar L) (by linarith)
  have h2 := Sums.sum_log_div_le T (lStar L) (by linarith)
  rw [hfil] at h1 h2
  have hc := card_le_of_le T (lStar L) (by linarith) hT
  have hlog := log_lStar_le L
  have hL1 := L_ge_one L
  have hlsb := lStar_le L
  have hb := one_le_b L
  have hh := hB_le L hC P hPar hL
  have hh1 := one_le_hB L
  have hlh : Real.log (hB L) ≤ large₂ L + 1 := by
    have := Real.log_le_log (by linarith) hh
    rw [Real.log_mul (by norm_num) (by linarith), b_eq, Real.log_exp] at this
    have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hlsL : lStar L * large₂ L ≤ L.sc.b := by
    rw [le_div_iff₀ (by linarith)] at hlsb; exact hlsb
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have e1 : ∑ l ∈ T, Real.log l ≤ L.sc.b := by
    refine h1.trans ?_
    calc lStar L * Real.log (lStar L) ≤ lStar L * large₂ L := mul_le_mul_of_nonneg_left hlog (by linarith)
      _ ≤ L.sc.b := hlsL
  have e2 : hB L * ∑ l ∈ T, Real.log l / l ≤ 8 * L.sc.b * large₂ L ^ 2 := by
    have : (1 + Real.log (lStar L)) ^ 2 ≤ (2 * large₂ L) ^ 2 := by
      have : 0 ≤ Real.log (lStar L) := Real.log_nonneg (by linarith)
      gcongr; linarith
    calc hB L * ∑ l ∈ T, Real.log l / l ≤ (2 * L.sc.b) * (2 * large₂ L) ^ 2 :=
          mul_le_mul hh (h2.trans this) (Finset.sum_nonneg (fun l _ => by positivity)) (by linarith)
      _ = 8 * L.sc.b * large₂ L ^ 2 := by ring
  have e3 : (T.card : ℝ) * Real.log (hB L) ≤ 2 * L.sc.b := by
    have h0 : 0 ≤ Real.log (hB L) := Real.log_nonneg hh1
    calc (T.card : ℝ) * Real.log (hB L) ≤ lStar L * (large₂ L + 1) := mul_le_mul hc hlh h0 (by linarith)
      _ ≤ lStar L * (2 * large₂ L) := by gcongr; linarith
      _ = 2 * (lStar L * large₂ L) := by ring
      _ ≤ 2 * L.sc.b := by linarith
  have : L.sc.b ≤ L.sc.b * large₂ L ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith)
  linarith
end Formalism.MainNotions.TwistedPlaces
