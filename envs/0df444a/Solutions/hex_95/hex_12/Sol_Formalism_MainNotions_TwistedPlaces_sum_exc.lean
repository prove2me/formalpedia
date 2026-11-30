-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.sum_exc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:08:14.898129+00:00
-- url     : https://prove2.me/submissions/3cc4cc76-edbe-45b4-8ef0-367c42a1b5df

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_af.hex_e9.Thm_Formalism_MainNotions_TwistedPlaces_one_le_U
import Theorems.hex_65.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_x_le_U
import Theorems.hex_72.hex_1a.Thm_Formalism_MainNotions_TwistedPlaces_exc_pt
import Theorems.hex_f2.hex_08.Thm_Formalism_MainNotions_TwistedPlaces_lenB_nonneg
import Theorems.hex_cb.hex_6d.Thm_Formalism_MainNotions_TwistedPlaces_bbB_nonneg
import Theorems.hex_a9.hex_9f.Thm_Formalism_MainNotions_TwistedPlaces_card_exc_le
import Theorems.hex_8b.hex_a7.Thm_Formalism_MainNotions_TwistedPlaces_b_eq
import Theorems.hex_e5.hex_d3.Thm_Formalism_MainNotions_TwistedPlaces_log_le_x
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
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (tb : Tab L) (hE : LargePrimeLengthVanishing L tb) (hX : ExceptionalPrimesBounded L tb) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l ∈ tb.exc ∧ lStar L < l) :
    ∑ l ∈ T, Real.log l * (bbB L C + lenB L C l) ≤ 1164000 * (C + 1) ^ 2 * Ub L C ^ 18 := by
  have hU1 := one_le_U L hC P hPar hL
  set U := Ub L C with hUdef
  have hLg := (log_le_x L hC P hPar hL).trans (x_le_U L hC P hPar hL)
  have hls := seven_lt_lStar L P
  have hpt : ∀ l ∈ T, Real.log l * (bbB L C + lenB L C l) ≤ 3000 * (C + 1) ^ 2 * U ^ 10 := by
    intro l hl
    obtain ⟨hle, hlt⟩ := hT l hl
    have hl2 : 2 ≤ l := by
      have : (7 : ℝ) < l := by linarith
      have : 7 < l := by exact_mod_cast this
      omega
    have h3b := hX l hle
    have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    have hlog : Real.log l ≤ 3 * U := by
      have := Real.log_le_log hl0 h3b
      rw [Real.log_mul (by norm_num) (by linarith [one_le_b L]), b_eq, Real.log_exp] at this
      have : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
      linarith
    have hg := exc_pt L hC P hPar hL hlt
    have hg0 : 0 ≤ bbB L C + lenB L C l := by
      have := bbB_nonneg L hC; have := lenB_nonneg L hC hl2; linarith
    calc Real.log l * (bbB L C + lenB L C l) ≤ (3 * U) * (1000 * (C + 1) ^ 2 * U ^ 9) :=
          mul_le_mul hlog hg hg0 (by linarith)
      _ = 3000 * (C + 1) ^ 2 * U ^ 10 := by ring
  have hsub : T ⊆ tb.exc := fun l hl => (hT l hl).1
  have hcard : (T.card : ℝ) ≤ 388 * U ^ 8 := by
    have := Finset.card_le_card hsub
    have : (T.card : ℝ) ≤ tb.exc.card := by exact_mod_cast this
    linarith [card_exc_le L hC P hPar hL tb hE]
  calc ∑ l ∈ T, Real.log l * (bbB L C + lenB L C l) ≤ T.card • (3000 * (C + 1) ^ 2 * U ^ 10) :=
        Finset.sum_le_card_nsmul _ _ _ hpt
    _ = (T.card : ℝ) * (3000 * (C + 1) ^ 2 * U ^ 10) := by rw [nsmul_eq_mul]
    _ ≤ (388 * U ^ 8) * (3000 * (C + 1) ^ 2 * U ^ 10) := by
        apply mul_le_mul_of_nonneg_right hcard; positivity
    _ = 1164000 * (C + 1) ^ 2 * U ^ 18 := by ring
end Formalism.MainNotions.TwistedPlaces
