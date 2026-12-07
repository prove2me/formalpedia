-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUC.GxLe.one_var_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:37.331986+00:00
-- url     : https://prove2.me/submissions/1eea1c5e-b8a1-4e3e-820e-6fcfb2ed7cb0

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_17.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeConstMulTorus
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC GlobalTheory.CompanionTheory.PerUC.GxLe
namespace GlobalTheory.CompanionTheory.PerUC.GxLe
theorem _root_.solution (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (r Y : ℝ) (N : ℕ) (hN : 3 ≤ N)
    (hr1 : 1 ≤ r) (h1 : r ^ 2 / 4 ≤ Y) (h2 : Y ≤ r ^ 2) :
    r ^ (2 * s) * ((1 + |Real.log Y|) / (1 + Y) ^ N) ≤ (51 + 2 / s) * min (r ^ s) (r⁻¹ ^ s) := by
  have hr : 0 < r := by linarith
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) h1
  have hp : 0 < r ^ s := Real.rpow_pos_of_pos hr _
  have hq0 : 0 < r⁻¹ ^ s := Real.rpow_pos_of_pos (inv_pos.2 hr) _
  have hq : r⁻¹ ^ s * r ^ s = 1 := by
    rw [← Real.mul_rpow (inv_nonneg.2 hr.le) hr.le, inv_mul_cancel₀ hr.ne', Real.one_rpow]
  have hq1 : r⁻¹ ^ s ≤ 1 :=
    Real.rpow_le_one (inv_nonneg.2 hr.le) (inv_le_one_of_one_le₀ hr1) hs0.le
  have hp1 : 1 ≤ r ^ s := Real.one_le_rpow hr1 hs0.le
  have hmin : min (r ^ s) (r⁻¹ ^ s) = r⁻¹ ^ s := min_eq_right (hq1.trans hp1)
  have hlog4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    have := Real.log_two_lt_d9
    linarith
  have hW1 : 1 ≤ 1 + Y := by linarith
  have hW0 : 0 < 1 + Y := by linarith
  have hL : 1 + |Real.log Y| ≤ 3 * (1 + Y) := by
    by_cases hY1 : 1 ≤ Y
    · rw [abs_of_nonneg (Real.log_nonneg hY1)]
      have := Real.log_le_sub_one_of_pos hY
      linarith
    · have hY2 : Y ≤ 1 := (not_le.1 hY1).le
      rw [abs_of_nonpos (Real.log_nonpos hY.le hY2)]
      have hq4 : (4 : ℝ)⁻¹ ≤ Y := by nlinarith
      have := Real.log_le_log (by norm_num) hq4
      rw [Real.log_inv] at this
      linarith
  have hr3 : r ^ (3 * s) ≤ 16 * (1 + Y) ^ 2 := by
    have a1 : r ^ (3 * s) ≤ r ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have a2 : r ^ (3 : ℝ) = r ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have a3 : r ^ 2 ≤ 4 * (1 + Y) := by linarith
    have a4 : r ^ 3 ≤ r ^ 2 * r ^ 2 := by nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (sub_nonneg.2 hr1), mul_nonneg (mul_nonneg (sq_nonneg r) hr.le) (sub_nonneg.2 hr1)]
    have a5 : r ^ 2 * r ^ 2 ≤ (4 * (1 + Y)) * (4 * (1 + Y)) :=
      mul_le_mul a3 a3 (by positivity) (by positivity)
    rw [a2] at a1
    calc r ^ (3 * s) ≤ r ^ 3 := a1
      _ ≤ r ^ 2 * r ^ 2 := a4
      _ ≤ (4 * (1 + Y)) * (4 * (1 + Y)) := a5
      _ = 16 * (1 + Y) ^ 2 := by ring
  have hWN : (1 + Y) ^ 3 ≤ (1 + Y) ^ N := pow_le_pow_right₀ hW1 hN
  have hmain : r ^ (3 * s) * (1 + |Real.log Y|) ≤ 48 * (1 + Y) ^ N := by
    calc r ^ (3 * s) * (1 + |Real.log Y|) ≤ 16 * (1 + Y) ^ 2 * (3 * (1 + Y)) :=
          mul_le_mul hr3 hL (by positivity) (by positivity)
      _ = 48 * (1 + Y) ^ 3 := by ring
      _ ≤ 48 * (1 + Y) ^ N := by linarith
  have h3 : r ^ (3 * s) = r ^ (2 * s) * r ^ s := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hWp : 0 < (1 + Y) ^ N := by positivity
  rw [hmin]
  have hs2 : 0 < 2 / s := by positivity
  calc r ^ (2 * s) * ((1 + |Real.log Y|) / (1 + Y) ^ N)
      = (r ^ (2 * s) * (r⁻¹ ^ s * r ^ s)) * ((1 + |Real.log Y|) / (1 + Y) ^ N) := by
        rw [hq, mul_one]
    _ = (r ^ (3 * s) * (1 + |Real.log Y|) / (1 + Y) ^ N) * r⁻¹ ^ s := by rw [h3]; ring
    _ ≤ 48 * r⁻¹ ^ s :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hWp).2 hmain) hq0.le
    _ ≤ (51 + 2 / s) * r⁻¹ ^ s := mul_le_mul_of_nonneg_right (by linarith) hq0.le
end GlobalTheory.CompanionTheory.PerUC.GxLe
