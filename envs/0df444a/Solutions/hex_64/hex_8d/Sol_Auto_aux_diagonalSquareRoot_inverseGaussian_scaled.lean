-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_inverseGaussian_scaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:21:46.683725+00:00
-- url     : https://prove2.me/submissions/12450c2d-c563-4c17-9857-062ab9b992a7

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_92.hex_a6.Thm_Auto_aux_inverseFourier_comp_mul_pos
public import Theorems.hex_db.hex_28.Thm_Auto_gaussian_fourier_fixed


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (a x : ℝ) (ha : 0 < a) :
    FourierTransformInv.fourierInv (fun ξ : ℝ => (Auto.gaussian (a * ξ) : ℂ)) x =
      (gaussianRescale a x : ℂ) := by
  rw [aux_inverseFourier_comp_mul_pos (fun ξ : ℝ => (Auto.gaussian ξ : ℂ)) a x ha]
  have hbase : FourierTransformInv.fourierInv (fun ξ : ℝ => (Auto.gaussian ξ : ℂ)) =
      fun x : ℝ => (Auto.gaussian x : ℂ) := by
    funext y
    rw [Real.fourierInv_eq_fourier_neg, gaussian_fourier_fixed]
    simp [Auto.gaussian]
  rw [hbase]
  simp [gaussianRescale]
end Auto
