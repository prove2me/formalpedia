-- Prove2me | solution 1 for Auto.aux_phiThreeProduct.triple_profile_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:56:42.701078+00:00
-- url     : https://prove2.me/submissions/d78d7371-8323-4c59-85e4-74475558ef26

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_59.hex_12.Thm_Auto_aux_phiThreeProduct_pair_profile_bounds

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
theorem _root_.solution (c : ℝ) (hc : 1 ≤ c)
    (A B C : ℝ → ℂ) (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 3 B)
    (hC : ContDiff ℝ 3 C) (x : ℝ)
    (hA0 : ‖iteratedDeriv 0 A x‖ ≤ 4)
    (hA1 : ‖iteratedDeriv 1 A x‖ ≤ 4)
    (hA2 : ‖iteratedDeriv 2 A x‖ ≤ 86)
    (hA3 : ‖iteratedDeriv 3 A x‖ ≤ 2048)
    (hB0 : ‖iteratedDeriv 0 B x‖ ≤ 1)
    (hB1 : ‖iteratedDeriv 1 B x‖ ≤ 4 * c)
    (hB2 : ‖iteratedDeriv 2 B x‖ ≤ 16 * c)
    (hB3 : ‖iteratedDeriv 3 B x‖ ≤ 64 * c)
    (hC0 : ‖iteratedDeriv 0 C x‖ ≤ 1)
    (hC1 : ‖iteratedDeriv 1 C x‖ ≤ 3 * c)
    (hC2 : ‖iteratedDeriv 2 C x‖ ≤ 5 * c)
    (hC3 : ‖iteratedDeriv 3 C x‖ ≤ 9 * c) :
    ∀ m : ℕ, m < 4 → ‖iteratedDeriv m (A * B * C) x‖ ≤ D c m := by
  intro m hm
  interval_cases m
  · simp only [iteratedDeriv_zero]
    calc
      ‖(A * B * C) x‖ = ‖A x‖ * ‖B x‖ * ‖C x‖ := by
        simp only [Pi.mul_apply, norm_mul]
      _ ≤ 4 * 1 * 1 := by
        have hA0' : ‖A x‖ ≤ 4 := by simpa only [iteratedDeriv_zero] using hA0
        have hB0' : ‖B x‖ ≤ 1 := by simpa only [iteratedDeriv_zero] using hB0
        have hC0' : ‖C x‖ ≤ 1 := by simpa only [iteratedDeriv_zero] using hC0
        gcongr
      _ = D c 0 := by simp [D]
  · have hAB : ContDiffAt ℝ 1 (A * B) x :=
      ((hA.of_le (by norm_num)).mul (hB.of_le (by norm_num))).contDiffAt
    have hC1' : ContDiffAt ℝ 1 C x := (hC.of_le (by norm_num)).contDiffAt
    rw [iteratedDeriv_mul hAB hC1']
    norm_num [Finset.sum_range_succ]
    have hAat : DifferentiableAt ℝ A x :=
      (hA.differentiable (by norm_num)).differentiableAt
    have hBat : DifferentiableAt ℝ B x :=
      (hB.differentiable (by norm_num)).differentiableAt
    rw [deriv_mul hAat hBat]
    have hA0' : ‖A x‖ ≤ 4 := by simpa only [iteratedDeriv_zero] using hA0
    have hA1' : ‖deriv A x‖ ≤ 4 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hA1
    have hB0' : ‖B x‖ ≤ 1 := by simpa only [iteratedDeriv_zero] using hB0
    have hB1' : ‖deriv B x‖ ≤ 4*c := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hB1
    have hC0' : ‖C x‖ ≤ 1 := by simpa only [iteratedDeriv_zero] using hC0
    have hC1' : ‖deriv C x‖ ≤ 3*c := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hC1
    have hexpand :
        A x * B x * deriv C x + (deriv A x * B x + A x * deriv B x) * C x =
          A x * B x * deriv C x + deriv A x * B x * C x + A x * deriv B x * C x := by
      ring
    rw [hexpand]
    calc
      ‖A x * B x * deriv C x + deriv A x * B x * C x + A x * deriv B x * C x‖ ≤
          ‖A x * B x * deriv C x‖ + ‖deriv A x * B x * C x‖ +
            ‖A x * deriv B x * C x‖ := by
          calc
            _ ≤ ‖A x * B x * deriv C x + deriv A x * B x * C x‖ +
                ‖A x * deriv B x * C x‖ := norm_add_le _ _
            _ ≤ _ := by gcongr; exact norm_add_le _ _
      _ = ‖A x‖ * ‖B x‖ * ‖deriv C x‖ + ‖deriv A x‖ * ‖B x‖ * ‖C x‖ +
            ‖A x‖ * ‖deriv B x‖ * ‖C x‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
      _ ≤ 4 * 1 * (3*c) + 4 * 1 * 1 + 4 * (4*c) * 1 := by gcongr
      _ = D c 1 := by simp [D]; ring
  · have hAB : ContDiffAt ℝ 2 (A * B) x :=
      ((hA.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).mul
        (hB.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num))).contDiffAt
    have hC2' : ContDiffAt ℝ 2 C x :=
      (hC.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).contDiffAt
    rw [iteratedDeriv_mul hAB hC2']
    norm_num [Finset.sum_range_succ]
    have hAat : DifferentiableAt ℝ A x :=
      (hA.differentiable (by norm_num)).differentiableAt
    have hBat : DifferentiableAt ℝ B x :=
      (hB.differentiable (by norm_num)).differentiableAt
    have hA2at : ContDiffAt ℝ 2 A x :=
      (hA.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).contDiffAt
    have hB2at : ContDiffAt ℝ 2 B x :=
      (hB.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).contDiffAt
    rw [deriv_mul hAat hBat, iteratedDeriv_mul hA2at hB2at]
    norm_num [Finset.sum_range_succ]
    have hA0' : ‖A x‖ ≤ 4 := by simpa only [iteratedDeriv_zero] using hA0
    have hA1' : ‖deriv A x‖ ≤ 4 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hA1
    have hA2' : ‖iteratedDeriv 2 A x‖ ≤ 86 := hA2
    have hB0' : ‖B x‖ ≤ 1 := by simpa only [iteratedDeriv_zero] using hB0
    have hB1' : ‖deriv B x‖ ≤ 4*c := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hB1
    have hB2' : ‖iteratedDeriv 2 B x‖ ≤ 16*c := hB2
    have hC0' : ‖C x‖ ≤ 1 := by simpa only [iteratedDeriv_zero] using hC0
    have hC1' : ‖deriv C x‖ ≤ 3*c := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hC1
    have hC2' : ‖iteratedDeriv 2 C x‖ ≤ 5*c := hC2
    have hexpand :
        A x * B x * iteratedDeriv 2 C x +
          2 * (deriv A x * B x + A x * deriv B x) * deriv C x +
          (A x * iteratedDeriv 2 B x + 2 * deriv A x * deriv B x +
            iteratedDeriv 2 A x * B x) * C x =
        A x * B x * iteratedDeriv 2 C x +
          2 * deriv A x * B x * deriv C x +
          2 * A x * deriv B x * deriv C x +
          A x * iteratedDeriv 2 B x * C x +
          2 * deriv A x * deriv B x * C x +
          iteratedDeriv 2 A x * B x * C x := by ring
    rw [hexpand]
    calc
      ‖A x * B x * iteratedDeriv 2 C x +
          2 * deriv A x * B x * deriv C x +
          2 * A x * deriv B x * deriv C x +
          A x * iteratedDeriv 2 B x * C x +
          2 * deriv A x * deriv B x * C x +
          iteratedDeriv 2 A x * B x * C x‖ ≤
          ‖A x * B x * iteratedDeriv 2 C x‖ +
          ‖2 * deriv A x * B x * deriv C x‖ +
          ‖2 * A x * deriv B x * deriv C x‖ +
          ‖A x * iteratedDeriv 2 B x * C x‖ +
          ‖2 * deriv A x * deriv B x * C x‖ +
          ‖iteratedDeriv 2 A x * B x * C x‖ := by
        calc
          _ ≤ ‖A x * B x * iteratedDeriv 2 C x +
              2 * deriv A x * B x * deriv C x +
              2 * A x * deriv B x * deriv C x +
              A x * iteratedDeriv 2 B x * C x +
              2 * deriv A x * deriv B x * C x‖ +
              ‖iteratedDeriv 2 A x * B x * C x‖ := norm_add_le _ _
          _ ≤ (‖A x * B x * iteratedDeriv 2 C x +
              2 * deriv A x * B x * deriv C x +
              2 * A x * deriv B x * deriv C x +
              A x * iteratedDeriv 2 B x * C x‖ +
              ‖2 * deriv A x * deriv B x * C x‖) +
              ‖iteratedDeriv 2 A x * B x * C x‖ := by
                gcongr
                exact norm_add_le _ _
          _ ≤ ((‖A x * B x * iteratedDeriv 2 C x +
              2 * deriv A x * B x * deriv C x +
              2 * A x * deriv B x * deriv C x‖ +
              ‖A x * iteratedDeriv 2 B x * C x‖) +
              ‖2 * deriv A x * deriv B x * C x‖) +
              ‖iteratedDeriv 2 A x * B x * C x‖ := by
                gcongr
                exact norm_add_le _ _
          _ ≤ (((‖A x * B x * iteratedDeriv 2 C x +
              2 * deriv A x * B x * deriv C x‖ +
              ‖2 * A x * deriv B x * deriv C x‖) +
              ‖A x * iteratedDeriv 2 B x * C x‖) +
              ‖2 * deriv A x * deriv B x * C x‖) +
              ‖iteratedDeriv 2 A x * B x * C x‖ := by
                gcongr
                exact norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      _ = ‖A x‖ * ‖B x‖ * ‖iteratedDeriv 2 C x‖ +
          2 * ‖deriv A x‖ * ‖B x‖ * ‖deriv C x‖ +
          2 * ‖A x‖ * ‖deriv B x‖ * ‖deriv C x‖ +
          ‖A x‖ * ‖iteratedDeriv 2 B x‖ * ‖C x‖ +
          2 * ‖deriv A x‖ * ‖deriv B x‖ * ‖C x‖ +
          ‖iteratedDeriv 2 A x‖ * ‖B x‖ * ‖C x‖ := by
            norm_num [norm_mul]
      _ ≤ 4 * 1 * (5*c) + 2 * 4 * 1 * (3*c) + 2 * 4 * (4*c) * (3*c) +
          4 * (16*c) * 1 + 2 * 4 * (4*c) * 1 + 86 * 1 * 1 := by
            gcongr
      _ = D c 2 := by simp [D]; ring
  · rcases pair_profile_bounds c A B hA hB x hA0 hA1 hA2 hA3 hB0 hB1 hB2 hB3 with
      ⟨hAB0, hAB1, hAB2, hAB3⟩
    have hAB3at : ContDiffAt ℝ 3 (A * B) x := (hA.mul hB).contDiffAt
    have hC3at : ContDiffAt ℝ 3 C x := hC.contDiffAt
    rw [iteratedDeriv_mul hAB3at hC3at]
    norm_num [Finset.sum_range_succ]
    have hAB0' : ‖(A * B) x‖ ≤ 4 := by
      simpa only [iteratedDeriv_zero] using hAB0
    have hAB1' : ‖deriv (A * B) x‖ ≤ 4 + 16 * c := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hAB1
    have hAB2' : ‖iteratedDeriv 2 (A * B) x‖ ≤ 96 * c + 86 := hAB2
    have hAB3' : ‖iteratedDeriv 3 (A * B) x‖ ≤ 1480 * c + 2048 := hAB3
    have hC0' : ‖C x‖ ≤ 1 := by simpa only [iteratedDeriv_zero] using hC0
    have hC1' : ‖deriv C x‖ ≤ 3*c := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hC1
    have hC2' : ‖iteratedDeriv 2 C x‖ ≤ 5*c := hC2
    have hC3' : ‖iteratedDeriv 3 C x‖ ≤ 9*c := hC3
    calc
      ‖(A * B) x * iteratedDeriv 3 C x +
          3 * deriv (A * B) x * iteratedDeriv 2 C x +
          3 * iteratedDeriv 2 (A * B) x * deriv C x +
          iteratedDeriv 3 (A * B) x * C x‖ ≤
          ‖(A * B) x * iteratedDeriv 3 C x‖ +
          ‖3 * deriv (A * B) x * iteratedDeriv 2 C x‖ +
          ‖3 * iteratedDeriv 2 (A * B) x * deriv C x‖ +
          ‖iteratedDeriv 3 (A * B) x * C x‖ := by
        calc
          _ ≤ ‖(A * B) x * iteratedDeriv 3 C x +
              3 * deriv (A * B) x * iteratedDeriv 2 C x +
              3 * iteratedDeriv 2 (A * B) x * deriv C x‖ +
              ‖iteratedDeriv 3 (A * B) x * C x‖ := norm_add_le _ _
          _ ≤ (‖(A * B) x * iteratedDeriv 3 C x +
              3 * deriv (A * B) x * iteratedDeriv 2 C x‖ +
              ‖3 * iteratedDeriv 2 (A * B) x * deriv C x‖) +
              ‖iteratedDeriv 3 (A * B) x * C x‖ := by
                gcongr
                exact norm_add_le _ _
          _ ≤ _ := by
            gcongr
            exact norm_add_le _ _
      _ = ‖(A * B) x‖ * ‖iteratedDeriv 3 C x‖ +
          3 * ‖deriv (A * B) x‖ * ‖iteratedDeriv 2 C x‖ +
          3 * ‖iteratedDeriv 2 (A * B) x‖ * ‖deriv C x‖ +
          ‖iteratedDeriv 3 (A * B) x‖ * ‖C x‖ := by
            norm_num [norm_mul]
      _ ≤ 4 * (9*c) + 3 * (4 + 16*c) * (5*c) +
          3 * (96*c + 86) * (3*c) + (1480*c + 2048) * 1 := by
            gcongr
      _ = D c 3 := by simp [D]; ring
end Auto.aux_phiThreeProduct
