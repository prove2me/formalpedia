-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_bracket
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:31:01.927336+00:00
-- url     : https://prove2.me/submissions/06ceaeb8-a6a1-4c7e-8c26-1fa681e90f0d

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9d.hex_a7.Thm_Auto_aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg
public import Theorems.hex_14.hex_95.Thm_Auto_aux_derivativeDiagonalSquareRoot_inv_mul_scaledBracketBump_two_le_bracket
public import Theorems.hex_84.hex_1b.Thm_Auto_gaussianRescale_deriv_bound


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t x : ℝ}
    (ht : 1 ≤ t) :
    |deriv (gaussianRescale t) x| ≤ C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  calc
    |deriv (gaussianRescale t) x| ≤
        t⁻¹ * C_gaussianBumpDecay 1 2 * scaledBracketBump 2 t x :=
      gaussianRescale_deriv_bound htpos
    _ = C_gaussianBumpDecay 1 2 * (t⁻¹ * scaledBracketBump 2 t x) := by ring
    _ ≤ C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 :=
      mul_le_mul_of_nonneg_left
        (aux_derivativeDiagonalSquareRoot_inv_mul_scaledBracketBump_two_le_bracket ht)
        (aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg 1 2)
end Auto
