-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_rhoScale_nonneg_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:48:51.372518+00:00
-- url     : https://prove2.me/submissions/74dad094-483f-4e4e-90d6-4ced1a901a33

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_96.hex_ee.Thm_Auto_sqrtGaussianDecay


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (r y : ℝ) (hr : 0 < r) :
    0 ≤ aux_diagonalSquareRoot_rhoScale r y ∧
      aux_diagonalSquareRoot_rhoScale r y ≤
        C_squareRootGaussianDecay * scaledBracketBump 2 r y := by
  have h := sqrtGaussianDecay.2 (r⁻¹ * y)
  constructor
  · unfold aux_diagonalSquareRoot_rhoScale
    exact mul_nonneg (inv_nonneg.mpr hr.le) h.1
  · unfold aux_diagonalSquareRoot_rhoScale scaledBracketBump
    have hinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
    calc
      r⁻¹ * aux_sqrtGaussianDecayKernel (r⁻¹ * y) ≤
          r⁻¹ * (C_squareRootGaussianDecay * ((1 + |r⁻¹ * y|)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left h.2 hinv
      _ = C_squareRootGaussianDecay *
          (r⁻¹ * (1 + |r⁻¹ * y|)⁻¹ ^ 2) := by ring
end Auto
