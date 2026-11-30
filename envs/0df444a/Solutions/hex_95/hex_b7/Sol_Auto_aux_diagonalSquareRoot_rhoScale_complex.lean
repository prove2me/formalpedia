-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_rhoScale_complex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:11.21399+00:00
-- url     : https://prove2.me/submissions/59a9c88e-d73a-4123-9ab6-8f4e128bf46d

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_79.hex_65.Thm_Auto_aux_diagonalSquareRoot_sqrtGaussianKernel_real

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (r x : ℝ) :
    (r⁻¹ : ℝ) • aux_sqrtGaussianKernel (r⁻¹ * x) =
      (aux_diagonalSquareRoot_rhoScale r x : ℂ) := by
  unfold aux_diagonalSquareRoot_rhoScale
  rw [aux_diagonalSquareRoot_sqrtGaussianKernel_real]
  simp
end Auto
