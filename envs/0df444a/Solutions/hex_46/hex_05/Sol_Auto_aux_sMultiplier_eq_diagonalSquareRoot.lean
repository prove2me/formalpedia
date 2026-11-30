-- Prove2me | solution 1 for Auto.aux_sMultiplier_eq_diagonalSquareRoot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:30:20.64838+00:00
-- url     : https://prove2.me/submissions/3e6b100a-14a9-4605-a6c9-28a50f4b285f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_1a.hex_aa.Thm_Auto_aux_squareRootGaussianDifference_eq_diagonalSquareRoot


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
    sMultiplier γ i j x =
      diagonalSquareRoot (aux_sMultiplierScale γ i (j - 1))
        (aux_sMultiplierScale γ i j) x := by
  classical
  by_cases h : γ.orientation i = 0
  · rw [sMultiplier, dif_pos h]
    rw [aux_squareRootGaussianDifference_eq_diagonalSquareRoot]
    simp [aux_sMultiplierScale, h]
  · rw [sMultiplier, dif_neg h]
    rw [aux_squareRootGaussianDifference_eq_diagonalSquareRoot]
    simp [aux_sMultiplierScale, h]
end Auto
