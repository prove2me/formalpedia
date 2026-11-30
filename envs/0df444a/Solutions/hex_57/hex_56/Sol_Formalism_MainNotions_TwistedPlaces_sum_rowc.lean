-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.sum_rowc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:52:35.364907+00:00
-- url     : https://prove2.me/submissions/923cf068-38d6-4ad4-b66a-56d63f9468be

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_c9.hex_c3.Thm_Formalism_MainNotions_TwistedPlaces_lA_ge
import Theorems.hex_60.hex_40.Thm_Formalism_MainNotions_TwistedPlaces_r_div_lA
import Theorems.hex_16.hex_b0.Thm_Formalism_MainNotions_TwistedPlaces_hB_le
import Theorems.hex_ba.hex_8e.Thm_Formalism_MainNotions_TwistedPlaces_four_le_Lg
import Theorems.hex_f8.hex_87.Thm_Formalism_MainNotions_TwistedPlaces_logA_sq
import Theorems.hex_23.hex_a8.Thm_Formalism_MainNotions_TwistedPlaces_Sums_sum_log_div_sq_tail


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
theorem _root_.solution (T : Finset ℕ) (hT : ∀ l ∈ T, lA L ≤ l) :
    ∑ l ∈ T, 4 * D.R.f * C * D.R.r * hB L * (Real.log l / (l : ℝ) ^ 2) ≤
      64 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 := by
  have hL4 := four_le_Lg L hC P hPar hL
  have hA2 : 2 ≤ lA L := by linarith [lA_ge L]
  have hs := Sums.sum_log_div_sq_tail T (lA L) hA2
  rw [Finset.filter_true_of_mem hT] at hs
  have hsq := logA_sq L hC P hPar hL
  have hA1 : 0 ≤ Real.log (lA L) := Real.log_nonneg (by linarith)
  have hlA2 : Real.log (lA L) + 2 ≤ large₂ L := by nlinarith
  have hrA := r_div_lA L
  have hh := hB_le L hC P hPar hL
  have hf : (0 : ℝ) ≤ D.R.f := by positivity
  have hm := m_ge_one D
  have hb := one_le_b L
  rw [← Finset.mul_sum]
  calc 4 * D.R.f * C * D.R.r * hB L * ∑ l ∈ T, Real.log l / (l : ℝ) ^ 2
      ≤ 4 * D.R.f * C * D.R.r * hB L * (4 * (Real.log (lA L) + 2) / lA L) := by
        apply mul_le_mul_of_nonneg_left hs; have := one_le_hB L; positivity
    _ = 16 * D.R.f * C * hB L * (Real.log (lA L) + 2) * ((D.R.r : ℝ) / lA L) := by ring
    _ ≤ 16 * D.R.f * C * (2 * L.sc.b) * large₂ L * (2 * D.R.m / large₂ L) := by
        gcongr
    _ = 64 * C * D.R.f * D.R.m * L.sc.b := by field_simp; ring
    _ ≤ 64 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 := by
        have : 1 ≤ large₂ L ^ 2 := by nlinarith
        have : 0 ≤ 64 * C * D.R.f * D.R.m * L.sc.b := by positivity
        nlinarith
end Formalism.MainNotions.TwistedPlaces
