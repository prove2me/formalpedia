-- Prove2me | solution 1 for Auto.aux_secondGaussianQ_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:18.523144+00:00
-- url     : https://prove2.me/submissions/dd30e009-88be-46fc-b766-871146cfe511

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d9.hex_52.Thm_Auto_aux_gaussianBumpEstimate_complexInverseGaussian_contDiff_at

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (phiHat : ℝ → ℂ) (mu lambda : ℝ)
    (hphi : ContDiff ℝ N phiHat) :
    ContDiff ℝ N (aux_secondGaussianQ phiHat mu lambda) := by
  change ContDiff ℝ N
    ((fun xi : ℝ => (((Auto.gaussian (mu * xi))⁻¹ : ℝ) : ℂ)) *
      (fun xi : ℝ => phiHat (lambda * xi) - phiHat xi))
  have hlin : ContDiff ℝ N (fun xi : ℝ => mu * xi) := by fun_prop
  have hinv : ContDiff ℝ N (fun xi : ℝ =>
      (((Auto.gaussian (mu * xi))⁻¹ : ℝ) : ℂ)) :=
    (aux_gaussianBumpEstimate_complexInverseGaussian_contDiff_at N).comp hlin
  have hscale : ContDiff ℝ N (fun xi : ℝ => phiHat (lambda * xi)) := by fun_prop
  exact hinv.mul (hscale.sub hphi)
end Auto
