-- Prove2me | solution 1 for Auto.aux_gaussianBumpEstimate_scaledInverseGaussian_iteratedDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:40.388706+00:00
-- url     : https://prove2.me/submissions/67c03687-9b85-4b4f-9f75-1f6f951fa98f

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_bc.hex_a2.Thm_Auto_aux_gaussianBumpEstimate_iteratedDeriv_ofReal
public import Theorems.hex_c0.hex_01.Thm_Auto_aux_gaussianBumpEstimate_inverseGaussian_contDiff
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
theorem _root_.solution
    (n : ℕ) (mu xi : ℝ) :
    iteratedDeriv n (fun x : ℝ => (((Auto.gaussian (mu * x))⁻¹ : ℝ) : ℂ)) xi =
      mu ^ n •
        ((iteratedDeriv n (fun y : ℝ => (Auto.gaussian y)⁻¹) (mu * xi) : ℝ) : ℂ) := by
  have hcomp := congrFun
    (iteratedDeriv_comp_const_smul
      (aux_gaussianBumpEstimate_complexInverseGaussian_contDiff_at n) mu) xi
  rw [aux_gaussianBumpEstimate_iteratedDeriv_ofReal n
    (fun y : ℝ => (Auto.gaussian y)⁻¹)
    (aux_gaussianBumpEstimate_inverseGaussian_contDiff n) (mu * xi)] at hcomp
  exact hcomp
end Auto
