-- Prove2me | solution 1 for Auto.aux_sMultiplier_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:08:17.25807+00:00
-- url     : https://prove2.me/submissions/62f99675-f448-4c9a-b833-b390f8db690f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_88.hex_73.Thm_Auto_aux_sMultiplierScale_spaced
public import Theorems.hex_46.hex_05.Thm_Auto_aux_sMultiplier_eq_diagonalSquareRoot
public import Theorems.hex_1a.hex_f8.Thm_Auto_derivativeDiagonalSquareRoot_differentiable


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) :
    Differentiable ℝ (sMultiplier γ i j) := by
  rw [show sMultiplier γ i j =
      diagonalSquareRoot (aux_sMultiplierScale γ i (j - 1))
        (aux_sMultiplierScale γ i j) by
    funext x
    exact aux_sMultiplier_eq_diagonalSquareRoot γ i j x]
  have hsp := aux_sMultiplierScale_spaced γ i (j - 1)
  apply derivativeDiagonalSquareRoot_differentiable
  · linarith [hsp.1]
  · convert hsp.2 using 1; ring_nf
end Auto
