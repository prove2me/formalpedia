-- Prove2me | solution 1 for Auto.aux_gaussianBumpEstimate_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:07.718135+00:00
-- url     : https://prove2.me/submissions/4310c329-95a5-4214-96e8-9cff149ef361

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
theorem _root_.solution (N : ℕ) (mu : ℝ) (phiHat : ℝ → ℂ)
    (hphi : ContDiff ℝ N phiHat) :
    ContDiff ℝ N (gaussianBumpQuotient mu phiHat) := by
  have hlin : ContDiff ℝ N (fun x : ℝ => mu * x) := by fun_prop
  have hinv : ContDiff ℝ N (fun x : ℝ => (((Auto.gaussian (mu * x))⁻¹ : ℝ) : ℂ)) :=
    (aux_gaussianBumpEstimate_complexInverseGaussian_contDiff_at N).comp hlin
  exact hinv.mul hphi
end Auto
