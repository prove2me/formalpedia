-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUC.GxLe.one_var_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:39.197822+00:00
-- url     : https://prove2.me/submissions/435b7fbb-d3a8-47c6-9839-e5dae40dec0b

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
theorem _root_.solution (s : ℝ) (hs0 : 0 < s) (r Y : ℝ) (N : ℕ) (hr : 0 < r) (hr1 : r ≤ 1)
    (h1 : r ^ 2 / 4 ≤ Y) (h2 : Y ≤ r ^ 2) :
    r ^ (2 * s) * ((1 + |Real.log Y|) / (1 + Y) ^ N) ≤ (51 + 2 / s) * min (r ^ s) (r⁻¹ ^ s) := by
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) h1
  have hp : 0 < r ^ s := Real.rpow_pos_of_pos hr _
  have hp1 : r ^ s ≤ 1 := Real.rpow_le_one hr.le hr1 hs0.le
  have hq : r⁻¹ ^ s * r ^ s = 1 := by
    rw [← Real.mul_rpow (inv_nonneg.2 hr.le) hr.le, inv_mul_cancel₀ hr.ne', Real.one_rpow]
  have hq1 : 1 ≤ r⁻¹ ^ s := Real.one_le_rpow ((one_le_inv₀ hr).2 hr1) hs0.le
  have hmin : min (r ^ s) (r⁻¹ ^ s) = r ^ s := min_eq_left (hp1.trans hq1)
  have hlog4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    have := Real.log_two_lt_d9
    linarith
  have hlogY : Real.log Y ≤ 0 := Real.log_nonpos hY.le (h2.trans (by nlinarith))
  have hlogr : Real.log (r ^ 2 / 4) ≤ Real.log Y := Real.log_le_log (by positivity) h1
  have hexp : Real.log (r ^ 2 / 4) = 2 * Real.log r - Real.log 4 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]; norm_num
  have habs : |Real.log Y| ≤ Real.log 4 + 2 * Real.log r⁻¹ := by
    rw [abs_of_nonpos hlogY, Real.log_inv]; linarith
  have hl : Real.log r⁻¹ ≤ r⁻¹ ^ s / s := Real.log_le_rpow_div (inv_nonneg.2 hr.le) hs0
  have hW : 1 ≤ (1 + Y) ^ N := one_le_pow₀ (by linarith)
  have hL0 : 0 ≤ 1 + |Real.log Y| := by positivity
  have hfrac : (1 + |Real.log Y|) / (1 + Y) ^ N ≤ 1 + |Real.log Y| := div_le_self hL0 hW
  have hkey : r ^ s * (1 + |Real.log Y|) ≤ 51 + 2 / s := by
    have e1 : r ^ s * (1 + |Real.log Y|) ≤ r ^ s * (3 + 2 * (r⁻¹ ^ s / s)) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      linarith
    have e2 : r ^ s * (3 + 2 * (r⁻¹ ^ s / s)) = 3 * r ^ s + 2 / s := by
      have : r ^ s * (2 * (r⁻¹ ^ s / s)) = 2 / s * (r⁻¹ ^ s * r ^ s) := by ring
      rw [mul_add, this, hq]; ring
    linarith
  rw [hmin, show r ^ (2 * s) = r ^ s * r ^ s by rw [two_mul, Real.rpow_add hr]]
  calc r ^ s * r ^ s * ((1 + |Real.log Y|) / (1 + Y) ^ N)
      ≤ r ^ s * r ^ s * (1 + |Real.log Y|) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (r ^ s * (1 + |Real.log Y|)) * r ^ s := by ring
    _ ≤ (51 + 2 / s) * r ^ s := mul_le_mul_of_nonneg_right hkey hp.le
end GlobalTheory.CompanionTheory.PerUC.GxLe
