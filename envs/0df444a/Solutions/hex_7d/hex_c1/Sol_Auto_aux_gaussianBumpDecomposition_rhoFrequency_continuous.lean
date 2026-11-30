-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_rhoFrequency_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:34:58.854955+00:00
-- url     : https://prove2.me/submissions/49d7c356-49a8-4926-99b3-ab7309826c57

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_5e.hex_a1.Thm_Auto_aux_gaussianBumpDecomposition_phiDifference_eventuallyEq_zero
public import Theorems.hex_9d.hex_41.Thm_Auto_aux_gaussianBumpDecomposition_gaussianDifference_rpow_continuousAt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (phiHat : ℝ → ℂ)
    (hphi : Continuous phiHat)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    {muMinus muPlus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧
      2 * lambdaMinus ≤ lambdaPlus ∧ lambdaPlus ≤ muPlus) :
    Continuous (fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu) := by
  rw [continuous_iff_continuousAt]
  intro xi
  by_cases hxi : xi = 0
  · subst xi
    have hzero := aux_gaussianBumpDecomposition_phiDifference_eventuallyEq_zero
      phiHat hplateau lambdaMinus lambdaPlus
    have hfreq :
        fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu =ᶠ[nhds 0]
          fun _ : ℝ => 0 := by
      filter_upwards [hzero] with y hy
      simp [fourScaleGaussianRhoFrequency, hy]
    exact continuousAt_const.congr_of_eventuallyEq hfreq
  · have hD : ContinuousAt
        (fun y : ℝ => phiHat (lambdaMinus * y) - phiHat (lambdaPlus * y)) xi :=
      ((hphi.comp (by fun_prop)).sub (hphi.comp (by fun_prop))).continuousAt
    have hmu : 2 * muMinus ≤ muPlus := hscales.1.trans (hscales.2.1.trans hscales.2.2)
    have hreal := aux_gaussianBumpDecomposition_gaussianDifference_rpow_continuousAt
      hmuMinus hmu hxi (nu := nu)
    have hG : ContinuousAt
        (fun y : ℝ =>
          ((Auto.gaussian (muMinus * y) - Auto.gaussian (muPlus * y)) ^ nu : ℝ)) xi :=
      hreal
    have hGc : ContinuousAt
        (fun y : ℝ =>
          (((Auto.gaussian (muMinus * y) -
            Auto.gaussian (muPlus * y)) ^ nu : ℝ) : ℂ)) xi := by
      simpa only [Function.comp_def] using Complex.continuous_ofReal.continuousAt.comp
        (f := fun y : ℝ =>
          ((Auto.gaussian (muMinus * y) -
            Auto.gaussian (muPlus * y)) ^ nu : ℝ)) hG
    change ContinuousAt (fun y : ℝ =>
      (phiHat (lambdaMinus * y) - phiHat (lambdaPlus * y)) *
        (((Auto.gaussian (muMinus * y) -
          Auto.gaussian (muPlus * y)) ^ nu : ℝ) : ℂ)) xi
    exact hD.mul hGc
end Auto
