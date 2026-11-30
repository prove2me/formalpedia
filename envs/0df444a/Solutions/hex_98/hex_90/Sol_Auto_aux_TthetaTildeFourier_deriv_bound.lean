-- Prove2me | solution 1 for Auto.aux_TthetaTildeFourier_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:07.078238+00:00
-- url     : https://prove2.me/submissions/cb9ffec3-d01a-4138-94cc-edf57ef55698

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_9e.hex_29.Thm_Auto_aux_thetaTilde_frequencyAnnulus_abs_upper
public import Theorems.hex_e6.hex_1f.Thm_Auto_aux_thetaTildeFourier_bounds_on_annulus
public import Theorems.hex_ea.hex_d2.Thm_Auto_aux_TthetaTildeFourier_formula
public import Theorems.hex_69.hex_90.Thm_Auto_aux_TthetaTildeFourier_deriv_zero_outside

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m (aux_TthetaTildeFourier b) xi‖ ≤
      (2 : ℝ) ^ 14 * C_uniPair := by
  by_cases hxi : xi ∈ aux_frequencyAnnulus
  · have habs : |xi| ≤ 1 := aux_thetaTilde_frequencyAnnulus_abs_upper hxi
    rcases aux_thetaTildeFourier_bounds_on_annulus b xi hxi with
      ⟨h0, h1, h2, h3⟩
    have h1' : ‖deriv (aux_thetaTildeFourier b) xi‖ ≤
        19 * C_uniPair := by
      simpa only [iteratedDeriv_one] using h1
    have hsum :
        (m : ℝ) * ‖iteratedDeriv m (aux_thetaTildeFourier b) xi‖ +
          |xi| * ‖iteratedDeriv (m + 1) (aux_thetaTildeFourier b) xi‖ ≤
          8043 * C_uniPair := by
      have hC : 0 ≤ C_uniPair := by norm_num [C_uniPair]
      interval_cases m
      · norm_num
        calc
          |xi| * ‖deriv (aux_thetaTildeFourier b) xi‖ ≤
              |xi| * (19 * C_uniPair) :=
            mul_le_mul_of_nonneg_left h1' (abs_nonneg xi)
          _ ≤ 1 * (19 * C_uniPair) := by
            exact mul_le_mul_of_nonneg_right habs (by positivity)
          _ ≤ 8043 * C_uniPair := by nlinarith
      · norm_num
        calc
          ‖deriv (aux_thetaTildeFourier b) xi‖ +
              |xi| * ‖iteratedDeriv 2 (aux_thetaTildeFourier b) xi‖ ≤
              1 * (19 * C_uniPair) + 1 * (309 * C_uniPair) := by
            gcongr
            simpa using h1'
          _ ≤ 8043 * C_uniPair := by nlinarith
      · norm_num
        calc
          2 * ‖iteratedDeriv 2 (aux_thetaTildeFourier b) xi‖ +
              |xi| * ‖iteratedDeriv 3 (aux_thetaTildeFourier b) xi‖ ≤
              2 * (309 * C_uniPair) + 1 * (7425 * C_uniPair) := by gcongr
          _ ≤ 8043 * C_uniPair := by nlinarith
    rw [aux_TthetaTildeFourier_formula]
    rw [norm_neg]
    calc
      ‖(m : ℂ) * iteratedDeriv m (aux_thetaTildeFourier b) xi +
          (xi : ℂ) * iteratedDeriv (m + 1)
            (aux_thetaTildeFourier b) xi‖ ≤
          ‖(m : ℂ) * iteratedDeriv m (aux_thetaTildeFourier b) xi‖ +
            ‖(xi : ℂ) * iteratedDeriv (m + 1)
              (aux_thetaTildeFourier b) xi‖ := norm_add_le _ _
      _ = (m : ℝ) * ‖iteratedDeriv m (aux_thetaTildeFourier b) xi‖ +
          |xi| * ‖iteratedDeriv (m + 1)
            (aux_thetaTildeFourier b) xi‖ := by
          rw [norm_mul, norm_mul, norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 8043 * C_uniPair := hsum
      _ ≤ (2 : ℝ) ^ 14 * C_uniPair := by
          have hC : 0 ≤ C_uniPair := by norm_num [C_uniPair]
          nlinarith
  · rw [aux_TthetaTildeFourier_deriv_zero_outside b m xi hxi, norm_zero]
    norm_num [C_uniPair]
end Auto
