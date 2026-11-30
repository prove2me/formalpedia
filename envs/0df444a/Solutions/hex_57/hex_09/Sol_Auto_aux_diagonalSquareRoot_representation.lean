-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:11.86563+00:00
-- url     : https://prove2.me/submissions/11e4c951-5057-4a8e-bf65-d38238f6f92f

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_cf.hex_94.Thm_Auto_aux_diagonalSquareRoot_complexRepresentation
public import Theorems.hex_85.hex_34.Thm_Auto_aux_diagonalSquareRoot_complexConvolution_eq_realConvolution

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) (x : ℝ) :
    diagonalSquareRoot t₀ t₁ x =
      gaussianRescale (t₀ * (Real.sqrt 2)⁻¹) x -
        ∫ y : ℝ, gaussianRescale (t₀ * (Real.sqrt 2)⁻¹) (x - y) *
          aux_diagonalSquareRoot_rhoScale (Real.sqrt (t₁ ^ 2 - t₀ ^ 2)) y := by
  have h := congrFun (aux_diagonalSquareRoot_complexRepresentation ht hscale) x
  change (FourierTransformInv.fourierInv
      (fun ξ : ℝ => (diagonalSquareRootFrequency t₀ t₁ ξ : ℂ)) x).re = _
  rw [h]
  simp only [Pi.sub_apply, Complex.sub_re, Complex.ofReal_re]
  rw [aux_diagonalSquareRoot_complexConvolution_eq_realConvolution]
  simp
end Auto
