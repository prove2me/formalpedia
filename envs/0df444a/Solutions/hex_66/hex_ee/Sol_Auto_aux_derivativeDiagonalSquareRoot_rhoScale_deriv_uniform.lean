-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_rhoScale_deriv_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:01:31.474776+00:00
-- url     : https://prove2.me/submissions/2e8f4684-b0c0-439e-a77f-e2bac7449b24

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9d.hex_a7.Thm_Auto_aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg
public import Theorems.hex_92.hex_19.Thm_Auto_aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv
public import Theorems.hex_13.hex_ec.Thm_Auto_aux_diagonalSquareRoot_rhoScale_deriv_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {r x : ℝ} (hr : 0 < r) :
    |deriv (aux_diagonalSquareRoot_rhoScale r) x| ≤
      C_gaussianBumpDecay 1 2 * r⁻¹ * r⁻¹ := by
  calc
    |deriv (aux_diagonalSquareRoot_rhoScale r) x| ≤
        C_gaussianBumpDecay 1 2 * r⁻¹ * scaledBracketBump 2 r x :=
      aux_diagonalSquareRoot_rhoScale_deriv_bound hr
    _ = (C_gaussianBumpDecay 1 2 * r⁻¹) * scaledBracketBump 2 r x := by ring
    _ ≤ (C_gaussianBumpDecay 1 2 * r⁻¹) * r⁻¹ :=
      mul_le_mul_of_nonneg_left
        (aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv hr)
        (mul_nonneg (aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg 1 2)
          (inv_nonneg.mpr hr.le))
    _ = C_gaussianBumpDecay 1 2 * r⁻¹ * r⁻¹ := by ring
end Auto
