-- Prove2me | solution 1 for Auto.aux_uniPairTrig.profiles_complex_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:08:07.928133+00:00
-- url     : https://prove2.me/submissions/00e7b652-7d94-4124-be77-a1c4e89c7ba0

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_ee.hex_18.Thm_Auto_aux_uniPairTrig_u_contDiff
public import Theorems.hex_6a.hex_be.Thm_Auto_aux_uniPairTrig_profiles_deriv_bound
public import Theorems.hex_bc.hex_a2.Thm_Auto_aux_gaussianBumpEstimate_iteratedDeriv_ofReal


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
open Auto.aux_uniPairTrig
namespace Auto.aux_uniPairTrig
theorem _root_.solution {H : ℝ → ℝ}
    (hH : ContDiff ℝ 4 H)
    (hH1 : ∀ x, ‖iteratedDeriv 1 H x‖ ≤ 8)
    (hH2 : ∀ x, ‖iteratedDeriv 2 H x‖ ≤ 128)
    (hH3 : ∀ x, ‖iteratedDeriv 3 H x‖ ≤ 4096)
    (m : ℕ) (hm : m ≤ 3) (x : ℝ) :
    ‖iteratedDeriv m (fun y => (A H y : ℂ)) x‖ ≤ 2 ^ 15 ∧
      ‖iteratedDeriv m (fun y => (B H y : ℂ)) x‖ ≤ 2 ^ 15 := by
  have hA : ContDiff ℝ 4 (A H) := (u_contDiff hH).cos
  have hB : ContDiff ℝ 4 (B H) := by
    unfold B
    exact contDiff_const.sub (u_contDiff hH).sin
  have hm4 : m + 1 ≤ 4 := by omega
  have hAm : ContDiff ℝ (m + 1) (A H) := hA.of_le (by exact_mod_cast hm4)
  have hBm : ContDiff ℝ (m + 1) (B H) := hB.of_le (by exact_mod_cast hm4)
  rw [aux_gaussianBumpEstimate_iteratedDeriv_ofReal m (A H) hAm x, Complex.norm_real,
    aux_gaussianBumpEstimate_iteratedDeriv_ofReal m (B H) hBm x, Complex.norm_real]
  have hreal := profiles_deriv_bound (hH.of_le (by norm_num)) hH1 hH2 hH3 x
  constructor
  · interval_cases m
    · change |Real.cos (u H x)| ≤ (2 : ℝ) ^ 15
      exact (Real.abs_cos_le_one _).trans (by norm_num)
    · exact hreal.1 1 (by norm_num) (by norm_num)
    · exact hreal.1 2 (by norm_num) (by norm_num)
    · exact hreal.1 3 (by norm_num) (by norm_num)
  · interval_cases m
    · change |1 - Real.sin (u H x)| ≤ (2 : ℝ) ^ 15
      calc
        |1 - Real.sin (u H x)| = |1 + -Real.sin (u H x)| := by rw [sub_eq_add_neg]
        _ ≤ |1| + |-Real.sin (u H x)| := abs_add_le _ _
        _ ≤ 1 + 1 := by
          rw [abs_neg]
          apply add_le_add
          · norm_num
          · exact Real.abs_sin_le_one _
        _ ≤ (2 : ℝ) ^ 15 := by norm_num
    · exact hreal.2 1 (by norm_num) (by norm_num)
    · exact hreal.2 2 (by norm_num) (by norm_num)
    · exact hreal.2 3 (by norm_num) (by norm_num)
end Auto.aux_uniPairTrig
