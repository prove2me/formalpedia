-- Prove2me | solution 1 for Auto.aux_deriv_sMultiplier_eq_diagonalSquareRoot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:40:29.436198+00:00
-- url     : https://prove2.me/submissions/6942c835-d234-4deb-873e-341cfb7cd290

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_a0.hex_ca.Thm_Auto_aux_squareRootGaussianDifference_deriv_eq_diagonalSquareRoot


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (x : ℝ) :
    deriv (sMultiplier γ i j) x =
      deriv (diagonalSquareRoot (aux_sMultiplierScale γ i (j - 1))
        (aux_sMultiplierScale γ i j)) x := by
  classical
  by_cases h : γ.orientation i = 0
  · rw [sMultiplier, dif_pos h]
    rw [aux_squareRootGaussianDifference_deriv_eq_diagonalSquareRoot]
    simp [aux_sMultiplierScale, h]
  · rw [sMultiplier, dif_neg h]
    rw [aux_squareRootGaussianDifference_deriv_eq_diagonalSquareRoot]
    simp [aux_sMultiplierScale, h]
end Auto
