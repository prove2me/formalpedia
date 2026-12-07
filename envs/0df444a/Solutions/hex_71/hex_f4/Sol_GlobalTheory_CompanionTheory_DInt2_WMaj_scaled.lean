-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.WMaj.scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:42.612509+00:00
-- url     : https://prove2.me/submissions/f57c92f0-8ea8-4a57-a876-5eeac7b87ccf

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_bd.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBound
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_CompanionTheory_DInt2_WMaj_norm_Wm
import Theorems.hex_5f.hex_ee.Thm_GlobalTheory_CompanionTheory_WeightClosed_real_factor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.WMaj
namespace GlobalTheory.CompanionTheory.DInt2.WMaj
theorem _root_.solution (k : ℕ) (hk : 3 ≤ k) (h : M22) (hΔ : 0 < (Matrix.of h).det) :
    (2 : ℝ) ^ ((2 * (k : ℝ) - 1) / 2) *
        (‖Wm k (Matrix.diagonal ![(1 / 2 : ℝ), 1] * (Matrix.of h)⁻¹)‖ *
          |(Matrix.of h).det| ^ (-(3 : ℝ) / 2)) =
      (Matrix.of h).det ^ (k - 1) * ‖al h‖ ^ (-(2 * (k : ℤ) - 1)) *
        Real.exp (-(Real.pi * uu h)) * ((Matrix.of h).det)⁻¹ := by
  have hreal := GlobalTheory.CompanionTheory.WeightClosed.real_factor k (by omega) _ hΔ
  rw [norm_Wm k h hΔ, abs_of_pos hΔ]
  set D := (Matrix.of h).det with hDdef
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hinv : 0 ≤ D⁻¹ := (inv_pos.mpr hΔ).le
  have h32 : D ^ (-(3 : ℝ) / 2) = D ^ (-(1 : ℝ) / 2) * D⁻¹ := by
    rw [← Real.rpow_neg_one D, ← Real.rpow_add hΔ]
    norm_num
  have h2 : (2 : ℝ) ^ ((2 * (k : ℝ) - 1) / 2) * (1 / 2 : ℝ) ^ ((2 * (k : ℝ) - 1) / 2) = 1 := by
    rw [← Real.mul_rpow (by norm_num) hhalf]
    norm_num
  rw [Real.mul_rpow hhalf hinv, h32, div_zpow, zpow_neg D, div_inv_eq_mul]
  calc _ = ((2 : ℝ) ^ ((2 * (k : ℝ) - 1) / 2) * (1 / 2 : ℝ) ^ ((2 * (k : ℝ) - 1) / 2)) *
        (D⁻¹ ^ ((2 * (k : ℝ) - 1) / 2) * D ^ (-(1 : ℝ) / 2) * D ^ (2 * (k : ℤ) - 1)) *
        (‖al h‖ ^ (-(2 * (k : ℤ) - 1)) * Real.exp (-(Real.pi * uu h)) * D⁻¹) := by ring
    _ = _ := by rw [h2, hreal]; ring
end GlobalTheory.CompanionTheory.DInt2.WMaj
