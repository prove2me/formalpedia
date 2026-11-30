-- Prove2me | solution 1 for Auto.aux_faaDiBruno_scaledGaussian_iteratedDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:04:08.432284+00:00
-- url     : https://prove2.me/submissions/9ebe3a0e-8a53-4f16-9bbe-f7e872f48564

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d8.hex_28.Thm_Auto_aux_gaussian_contDiff


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (t xi : ℝ) :
    iteratedDeriv k (fun y : ℝ => Auto.gaussian (t * y)) xi =
      t ^ k * iteratedDeriv k Auto.gaussian (t * xi) := by
  have hgauss : ContDiff ℝ k Auto.gaussian :=
    aux_gaussian_contDiff.of_le (by
      exact_mod_cast (show (k : ℕ∞) ≤ ⊤ by exact le_top))
  have hcomp := congrFun (iteratedDeriv_comp_const_smul hgauss t) xi
  simpa only [Function.comp_def, smul_eq_mul] using hcomp
end Auto
