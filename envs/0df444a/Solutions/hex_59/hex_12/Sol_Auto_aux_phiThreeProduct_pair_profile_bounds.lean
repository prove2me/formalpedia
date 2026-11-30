-- Prove2me | solution 1 for Auto.aux_phiThreeProduct.pair_profile_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:49:52.005233+00:00
-- url     : https://prove2.me/submissions/7690fb3e-f5a9-4008-a24b-411fbfe02e63

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThreeProduct
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeProduct
theorem _root_.solution (c : ℝ) (A B : ℝ → ℂ)
    (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 3 B) (x : ℝ)
    (hA0 : ‖iteratedDeriv 0 A x‖ ≤ 4)
    (hA1 : ‖iteratedDeriv 1 A x‖ ≤ 4)
    (hA2 : ‖iteratedDeriv 2 A x‖ ≤ 86)
    (hA3 : ‖iteratedDeriv 3 A x‖ ≤ 2048)
    (hB0 : ‖iteratedDeriv 0 B x‖ ≤ 1)
    (hB1 : ‖iteratedDeriv 1 B x‖ ≤ 4 * c)
    (hB2 : ‖iteratedDeriv 2 B x‖ ≤ 16 * c)
    (hB3 : ‖iteratedDeriv 3 B x‖ ≤ 64 * c) :
    ‖iteratedDeriv 0 (A * B) x‖ ≤ 4 ∧
      ‖iteratedDeriv 1 (A * B) x‖ ≤ 4 + 16*c ∧
      ‖iteratedDeriv 2 (A * B) x‖ ≤ 96*c + 86 ∧
      ‖iteratedDeriv 3 (A * B) x‖ ≤ 1480*c + 2048 := by
  have hAat : DifferentiableAt ℝ A x :=
    (hA.differentiable (by norm_num)).differentiableAt
  have hBat : DifferentiableAt ℝ B x :=
    (hB.differentiable (by norm_num)).differentiableAt
  have hA2at : ContDiffAt ℝ 2 A x :=
    (hA.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).contDiffAt
  have hB2at : ContDiffAt ℝ 2 B x :=
    (hB.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).contDiffAt
  have hA3at : ContDiffAt ℝ 3 A x := hA.contDiffAt
  have hB3at : ContDiffAt ℝ 3 B x := hB.contDiffAt
  have hA0' : ‖A x‖ ≤ 4 := by simpa only [iteratedDeriv_zero] using hA0
  have hA1' : ‖deriv A x‖ ≤ 4 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hA1
  have hB0' : ‖B x‖ ≤ 1 := by simpa only [iteratedDeriv_zero] using hB0
  have hB1' : ‖deriv B x‖ ≤ 4*c := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hB1
  constructor
  · change ‖A x * B x‖ ≤ 4
    rw [norm_mul]
    calc
      ‖A x‖ * ‖B x‖ ≤ 4 * 1 := by gcongr
      _ = 4 := by ring
  constructor
  · rw [iteratedDeriv_succ, iteratedDeriv_zero, deriv_mul hAat hBat]
    calc
      ‖deriv A x * B x + A x * deriv B x‖ ≤
          ‖deriv A x * B x‖ + ‖A x * deriv B x‖ := norm_add_le _ _
      _ = ‖deriv A x‖ * ‖B x‖ + ‖A x‖ * ‖deriv B x‖ := by rw [norm_mul, norm_mul]
      _ ≤ 4 * 1 + 4 * (4*c) := by gcongr
      _ = 4 + 16*c := by ring
  constructor
  · rw [iteratedDeriv_mul hA2at hB2at]
    norm_num [Finset.sum_range_succ]
    calc
      ‖A x * iteratedDeriv 2 B x + 2 * deriv A x * deriv B x +
          iteratedDeriv 2 A x * B x‖ ≤
          ‖A x * iteratedDeriv 2 B x‖ + ‖2 * deriv A x * deriv B x‖ +
            ‖iteratedDeriv 2 A x * B x‖ := by
        calc
          _ ≤ ‖A x * iteratedDeriv 2 B x + 2 * deriv A x * deriv B x‖ +
              ‖iteratedDeriv 2 A x * B x‖ := norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      _ = ‖A x‖ * ‖iteratedDeriv 2 B x‖ + 2 * ‖deriv A x‖ * ‖deriv B x‖ +
          ‖iteratedDeriv 2 A x‖ * ‖B x‖ := by norm_num [norm_mul]
      _ ≤ 4 * (16*c) + 2 * 4 * (4*c) + 86 * 1 := by gcongr
      _ = 96*c + 86 := by ring
  · rw [iteratedDeriv_mul hA3at hB3at]
    norm_num [Finset.sum_range_succ]
    calc
      ‖A x * iteratedDeriv 3 B x + 3 * deriv A x * iteratedDeriv 2 B x +
          3 * iteratedDeriv 2 A x * deriv B x + iteratedDeriv 3 A x * B x‖ ≤
          ‖A x * iteratedDeriv 3 B x‖ + ‖3 * deriv A x * iteratedDeriv 2 B x‖ +
          ‖3 * iteratedDeriv 2 A x * deriv B x‖ + ‖iteratedDeriv 3 A x * B x‖ := by
        calc
          _ ≤ ‖A x * iteratedDeriv 3 B x + 3 * deriv A x * iteratedDeriv 2 B x +
              3 * iteratedDeriv 2 A x * deriv B x‖ +
              ‖iteratedDeriv 3 A x * B x‖ := norm_add_le _ _
          _ ≤ (‖A x * iteratedDeriv 3 B x +
              3 * deriv A x * iteratedDeriv 2 B x‖ +
              ‖3 * iteratedDeriv 2 A x * deriv B x‖) +
              ‖iteratedDeriv 3 A x * B x‖ := by
                gcongr
                exact norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      _ = ‖A x‖ * ‖iteratedDeriv 3 B x‖ +
          3 * ‖deriv A x‖ * ‖iteratedDeriv 2 B x‖ +
          3 * ‖iteratedDeriv 2 A x‖ * ‖deriv B x‖ +
          ‖iteratedDeriv 3 A x‖ * ‖B x‖ := by norm_num [norm_mul]
      _ ≤ 4 * (64*c) + 3 * 4 * (16*c) + 3 * 86 * (4*c) + 2048 * 1 := by
        gcongr
      _ = 1480*c + 2048 := by ring
end Auto.aux_phiThreeProduct
