-- Prove2me | solution 1 for Auto.aux_fourier_standardBumpFinite_succ_eq_density
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:04:47.789206+00:00
-- url     : https://prove2.me/submissions/51a8870d-31be-44a0-a2d4-5cafa4f64e7b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_f8.hex_38.Thm_Auto_aux_standardBumpFiniteDensity_integrable
public import Theorems.hex_d1.hex_2b.Thm_Auto_aux_standardBumpComplexFiniteDensity_coe
public import Theorems.hex_e0.hex_f8.Thm_Auto_aux_fourier_standardBumpComplexFiniteDensity_eq_standardBumpFinite
public import Theorems.hex_2b.hex_c0.Thm_Auto_aux_continuous_standardBumpFiniteDensity_succ
public import Theorems.hex_e9.hex_28.Thm_Auto_aux_standardBumpFiniteDensity_even
public import Theorems.hex_8b.hex_66.Thm_Auto_aux_integrable_standardBumpFinite_succ

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (x : ℝ) :
    𝓕 (fun y : ℝ => (standardBumpFinite (n + 1) y : ℂ)) x =
      (aux_standardBumpFiniteDensity (n + 1) x : ℂ) := by
  let d : ℝ → ℂ := fun y => (aux_standardBumpFiniteDensity (n + 1) y : ℂ)
  let sb : ℝ → ℂ := fun y => (standardBumpFinite (n + 1) y : ℂ)
  have hdcont : Continuous d :=
    Complex.continuous_ofReal.comp (aux_continuous_standardBumpFiniteDensity_succ n)
  have hdint : Integrable d := by
    exact (aux_standardBumpFiniteDensity_integrable (n + 1)).ofReal
  have hsbint : Integrable sb := by
    exact (aux_integrable_standardBumpFinite_succ n).ofReal
  have hd : aux_standardBumpComplexFiniteDensity (n + 1) = d := by
    funext y
    exact aux_standardBumpComplexFiniteDensity_coe (n + 1) y
  have hF : 𝓕 d = sb := by
    rw [← hd]
    funext y
    exact aux_fourier_standardBumpComplexFiniteDensity_eq_standardBumpFinite (n + 1) y
  have hFdint : Integrable (𝓕 d) := by
    rw [hF]
    exact hsbint
  have hinv : 𝓕⁻ (𝓕 d) = d := hdcont.fourierInv_fourier_eq hdint hFdint
  have heven : ∀ y : ℝ, d (-y) = d y := fun y => by
    dsimp [d]
    rw [aux_standardBumpFiniteDensity_even]
  change 𝓕 sb x = d x
  calc
    𝓕 sb x = 𝓕 (𝓕 d) x := by rw [hF]
    _ = 𝓕⁻ (𝓕 d) (-x) := by
      simpa using (Real.fourierInv_eq_fourier_neg (𝓕 d) (-x)).symm
    _ = d (-x) := congrFun hinv (-x)
    _ = d x := heven x
end Auto
