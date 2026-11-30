-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.exc_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:52:18.129844+00:00
-- url     : https://prove2.me/submissions/8339c323-fc68-4fd2-ae2a-3ce350da9d8f

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_af.hex_e9.Thm_Formalism_MainNotions_TwistedPlaces_one_le_U
import Theorems.hex_65.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_x_le_U
import Theorems.hex_af.hex_5f.Thm_Formalism_MainNotions_TwistedPlaces_eta_le_U
import Theorems.hex_db.hex_76.Thm_Formalism_MainNotions_TwistedPlaces_S_le_U
import Theorems.hex_1b.hex_f2.Thm_Formalism_MainNotions_TwistedPlaces_ranks_le_U
import Theorems.hex_47.hex_89.Thm_Formalism_MainNotions_TwistedPlaces_Den_le_U
import Theorems.hex_73.hex_aa.Thm_Formalism_MainNotions_TwistedPlaces_lA_lt_lStar
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_44.hex_b2.Thm_Formalism_MainNotions_TwistedPlaces_b_div_lStar
import Theorems.hex_8b.hex_a7.Thm_Formalism_MainNotions_TwistedPlaces_b_eq
import Theorems.hex_d5.hex_5a.Thm_Formalism_MainNotions_TwistedPlaces_etaP_le
import Theorems.hex_16.hex_b0.Thm_Formalism_MainNotions_TwistedPlaces_hB_le
import Theorems.hex_1e.hex_25.Thm_Formalism_MainNotions_TwistedPlaces_lStar_gt
import Theorems.hex_d3.hex_2d.Thm_Formalism_MainNotions_TwistedPlaces_lStar_pos
import Theorems.hex_e5.hex_d3.Thm_Formalism_MainNotions_TwistedPlaces_log_le_x
import Theorems.hex_81.hex_e3.Thm_Formalism_MainNotions_TwistedPlaces_placeWeight_add_eta_le
import Theorems.hex_00.hex_64.Thm_Formalism_MainNotions_TwistedPlaces_seven_lt_lStar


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
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution {l : ℕ} (hl : lStar L < l) :
    bbB L C + lenB L C l ≤ 1000 * (C + 1) ^ 2 * Ub L C ^ 9 := by
  have hls := seven_lt_lStar L P
  have hl8 : (8 : ℝ) ≤ l := by
    have : 7 < (l : ℝ) := by linarith
    have : 7 < l := by exact_mod_cast this
    exact_mod_cast (show 8 ≤ l by omega)
  have hl0 : (0 : ℝ) < l := by linarith
  obtain ⟨hn, hk, ht, hm, hf, hr, hNt, hnV⟩ := ranks_le_U L hC P hPar hL
  have hU1 := one_le_U L hC P hPar hL
  set U := Ub L C with hUdef
  have hDen := Den_le_U L hC P hPar hL
  have hbD := b_div_lStar L
  have hh := hB_le L hC P hPar hL
  have hh1 := one_le_hB L
  have hls0 := lStar_pos L
  have hLg := (log_le_x L hC P hPar hL).trans (x_le_U L hC P hPar hL)
  have hL0 := Lg_nonneg L
  have hb1 := one_le_b L

  have hhl : hB L / l ≤ 2 * Den L := by
    calc hB L / l ≤ hB L / lStar L := div_le_div_of_nonneg_left (by linarith) hls0 hl.le
      _ ≤ 2 * L.sc.b / lStar L := by gcongr
      _ = 2 * (L.sc.b / lStar L) := by ring
      _ ≤ 2 * Den L := by linarith

  have hlog1 : 1 ≤ Real.log (l : ℝ) := by
    have : Real.exp 1 ≤ (l : ℝ) := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) this
  have hlogh : Real.log (hB L) ≤ large₂ L + 1 := by
    have := Real.log_le_log (by linarith) hh
    rw [Real.log_mul (by norm_num) (by linarith), b_eq, Real.log_exp] at this
    have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hlb : Real.logb l (hB L) ≤ large₂ L + 1 := by
    unfold Real.logb
    have h0 : 0 ≤ Real.log (hB L) := Real.log_nonneg hh1
    exact (div_le_self h0 hlog1).trans hlogh
  have hU7 : U ≤ U ^ 7 := by
    calc U = U ^ 1 := (pow_one U).symm
      _ ≤ U ^ 7 := pow_le_pow_right₀ hU1 (by norm_num)
  have hU79 : U ^ 7 * U ^ 2 = U ^ 9 := by ring
  have hePl : eP L C l ≤ C * (23 * U ^ 7) := by
    unfold eP
    apply mul_le_mul_of_nonneg_left _ hC.le
    have : (1 : ℝ) ≤ U ^ 7 := one_le_pow₀ hU1
    linarith
  have he0 := eP_nonneg L hC.le l

  have hbb : bbB L C ≤ 8 * C * U ^ 9 := by
    unfold bbB
    have h1 : (D.R.f : ℝ) * D.R.n * (D.R.t : ℝ) ^ 2 * D.R.nV * large₂ L ^ 2 ≤ (2 * U) * U * U ^ 2 * (4 * U ^ 2) * U ^ 2 := by
      gcongr
    have h2 : (2 * U) * U * U ^ 2 * (4 * U ^ 2) * U ^ 2 ≤ 8 * U ^ 9 := by
      have : U ^ 8 ≤ U ^ 9 := pow_le_pow_right₀ hU1 (by norm_num)
      nlinarith
    calc C * D.R.f * D.R.n * (D.R.t : ℝ) ^ 2 * D.R.nV * large₂ L ^ 2
        = C * ((D.R.f : ℝ) * D.R.n * (D.R.t : ℝ) ^ 2 * D.R.nV * large₂ L ^ 2) := by ring
      _ ≤ C * (8 * U ^ 9) := mul_le_mul_of_nonneg_left (h1.trans h2) hC.le
      _ = 8 * C * U ^ 9 := by ring
  have hf0 : (0 : ℝ) ≤ D.R.f := by positivity
  have hm0 : (0 : ℝ) ≤ D.R.m := by positivity
  have hr0 : (0 : ℝ) ≤ D.R.r := by positivity
  have hlen : lenB L C l ≤ (754 * C + 92 * C ^ 2) * U ^ 9 := by
    unfold lenB
    by_cases hs : SplitK D l
    · rw [if_pos hs]
      have : (2 * (D.R.f : ℝ) * D.R.m + D.R.f) ≤ 6 * U ^ 2 := by
        have : (D.R.f : ℝ) * D.R.m ≤ (2 * U) * U := mul_le_mul hf hm hm0 (by linarith)
        nlinarith
      calc (2 * (D.R.f : ℝ) * D.R.m + D.R.f) * eP L C l ≤ (6 * U ^ 2) * (C * (23 * U ^ 7)) :=
            mul_le_mul this hePl he0 (by positivity)
        _ = 138 * C * (U ^ 7 * U ^ 2) := by ring
        _ ≤ (754 * C + 92 * C ^ 2) * U ^ 9 := by
            rw [hU79]
            have h9 : 0 ≤ U ^ 9 := by positivity
            have : 138 * C ≤ 754 * C + 92 * C ^ 2 := by nlinarith only [hC]
            exact mul_le_mul_of_nonneg_right this h9
    · rw [if_neg hs]
      have hnb : ¬ ((l : ℝ) < lA L ∧ 4 * D.host.Lw < ordH D l) := by
        intro h; have := lA_lt_lStar L hC P hPar hL; linarith [h.1]
      rw [if_neg hnb]
      have hq : hB L / (l : ℝ) ^ 2 ≤ 20 * U ^ 7 := by
        have : hB L / (l : ℝ) ^ 2 ≤ hB L / l := by
          apply div_le_div_of_nonneg_left (by linarith only [hh1]) hl0
          rw [sq]; exact le_mul_of_one_le_left hl0.le (by linarith only [hl8])
        linarith only [this, hhl, hDen]
      have hfl : flatB L C l ≤ 18 * U ^ 7 := by
        unfold flatB
        have hwe := placeWeight_add_eta_le L P
        have hb'l : L.sc.b' < l := (lStar_gt L P).trans hl
        have h1 : (wP L + eta₃ L) / l ≤ 9 := by
          rw [div_le_iff₀ hl0]; linarith
        have hI : bandI L C l ≤ 1 := by unfold bandI; split_ifs <;> norm_num
        have hI0 := bandI_nonneg L C l
        have he4 := etaP_le L P
        have heU := eta_le_U L hC P hPar hL
        have hSU := S_le_U L hC P hPar hL
        have h2 : eta₃ L * bandI L C l ≤ 4 * U := by
          have := etaP_nonneg L
          calc eta₃ L * bandI L C l ≤ eta₃ L * 1 := mul_le_mul_of_nonneg_left hI this
            _ ≤ 4 * U := by linarith only [he4, heU]
        have h7 : (1 : ℝ) ≤ U ^ 7 := one_le_pow₀ hU1
        linarith only [h1, h2, hSU, hLg, hU7, h7]
      have hA : 4 * (D.R.f : ℝ) * (C * D.R.r * (hB L / (l : ℝ) ^ 2 + flatB L C l)) ≤ 608 * C * U ^ 9 := by
        have h1 : (D.R.f : ℝ) * D.R.r ≤ (2 * U) * (2 * U) := mul_le_mul hf hr hr0 (by linarith)
        have h2 : hB L / (l : ℝ) ^ 2 + flatB L C l ≤ 38 * U ^ 7 := by linarith only [hq, hfl]
        have h3 : 0 ≤ hB L / (l : ℝ) ^ 2 + flatB L C l := by
          have := flatB_nonneg L C l; have : 0 ≤ hB L / (l : ℝ) ^ 2 := by positivity
          linarith
        calc 4 * (D.R.f : ℝ) * (C * D.R.r * (hB L / (l : ℝ) ^ 2 + flatB L C l))
            = 4 * C * ((D.R.f : ℝ) * D.R.r) * (hB L / (l : ℝ) ^ 2 + flatB L C l) := by ring
          _ ≤ 4 * C * ((2 * U) * (2 * U)) * (38 * U ^ 7) := by gcongr
          _ = 608 * C * (U ^ 7 * U ^ 2) := by ring
          _ = 608 * C * U ^ 9 := by rw [hU79]
      have hB2 : 2 * (D.R.f : ℝ) * (C * D.R.m * eP L C l) ≤ 92 * C ^ 2 * U ^ 9 := by
        have h1 : (D.R.f : ℝ) * D.R.m ≤ (2 * U) * U := mul_le_mul hf hm hm0 (by linarith)
        calc 2 * (D.R.f : ℝ) * (C * D.R.m * eP L C l) = 2 * C * ((D.R.f : ℝ) * D.R.m) * eP L C l := by ring
          _ ≤ 2 * C * ((2 * U) * U) * (C * (23 * U ^ 7)) := by gcongr
          _ = 92 * C ^ 2 * (U ^ 7 * U ^ 2) := by ring
          _ = 92 * C ^ 2 * U ^ 9 := by rw [hU79]
      have h9 : 0 ≤ U ^ 9 := by positivity
      have : (608 * C) * U ^ 9 + 92 * C ^ 2 * U ^ 9 ≤ (754 * C + 92 * C ^ 2) * U ^ 9 := by
        have : 0 ≤ 146 * C * U ^ 9 := by positivity
        linarith only [this]
      linarith only [this, hA, hB2]
  have hU9 : 0 ≤ U ^ 9 := by positivity
  have : 8 * C * U ^ 9 + (754 * C + 92 * C ^ 2) * U ^ 9 ≤ 1000 * (C + 1) ^ 2 * U ^ 9 := by
    have h1 : 8 * C + (754 * C + 92 * C ^ 2) ≤ 1000 * (C + 1) ^ 2 := by nlinarith only [hC]
    have := mul_le_mul_of_nonneg_right h1 hU9
    linarith only [this]
  linarith only [this, hbb, hlen]
end Formalism.MainNotions.TwistedPlaces
