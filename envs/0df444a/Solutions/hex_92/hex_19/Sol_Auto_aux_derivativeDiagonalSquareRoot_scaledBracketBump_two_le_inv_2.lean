-- Prove2me | solution 2 for Auto.aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:04:46.383734+00:00
-- url     : https://prove2.me/submissions/8c4df5f1-3ae2-46f1-be7d-9a27c41f1674

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_57.hex_69.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_le_inv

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
    (ht : 0 < t) : scaledBracketBump 2 t x ≤ t⁻¹ := by
  rw [← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
  exact aux_diagonalSquareRoot_scaledBracketBumpReal_two_le_inv t x ht
end Auto
