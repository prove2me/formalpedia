-- Prove2me | solution 1 for Auto.aux_deriv_sMultiplier_bound_orientation_one_of_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:20.295403+00:00
-- url     : https://prove2.me/submissions/ed5f546b-91e5-48c6-bddb-d0600bfa8eee

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_93.hex_6a.Thm_Auto_aux_inv_mul_scaledBracketBump_two_le_of_le_scale
public import Theorems.hex_30.hex_eb.Thm_Auto_aux_hKernelShiftedScale_spaced
public import Theorems.hex_54.hex_c3.Thm_Auto_aux_C_derivativeDiagonalSquareRoot_two_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ)
    (horientation : γ.orientation i ≠ 0)
    (hdiagonal : ∀ x : ℝ,
      |deriv (sMultiplier γ i j) x| ≤ C_derivativeDiagonalSquareRoot 2 *
        ((aux_sMultiplierScale γ i (j - 1))⁻¹ *
            scaledBracketBump 2 (aux_sMultiplierScale γ i (j - 1)) x +
          (aux_sMultiplierScale γ i j)⁻¹ *
            scaledBracketBump 2 (aux_sMultiplierScale γ i j) x)) :
    ∀ x : ℝ, |deriv (sMultiplier γ i j) x| ≤ C_derivativeDiagonalSquareRoot 2 *
      ((aux_hKernelShiftedScale γ i 0 1 j)⁻¹ *
          scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 1 j) x +
        (aux_hKernelShiftedScale γ i 1 1 j)⁻¹ *
          scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) x) := by
  intro x
  have hsqrtOne : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hprev :
      aux_hKernelShiftedScale γ i 0 1 j ≤ aux_sMultiplierScale γ i (j - 1) := by
    have hpos := (γ.scales_spaced i 1 (j - 1)).1
    simpa [aux_hKernelShiftedScale, aux_sMultiplierScale, horientation] using
      (mul_le_mul_of_nonneg_right hsqrtOne hpos.le)
  have hcurr :
      aux_hKernelShiftedScale γ i 1 1 j ≤ aux_sMultiplierScale γ i j := by
    have hpos := (γ.scales_spaced i 1 j).1
    simpa [aux_hKernelShiftedScale, aux_sMultiplierScale, horientation] using
      (mul_le_mul_of_nonneg_right hsqrtOne hpos.le)
  have hprevBump := aux_inv_mul_scaledBracketBump_two_le_of_le_scale (x := x)
    ((aux_hKernelShiftedScale_spaced γ i 0 1 j).1) hprev
  have hcurrBump := aux_inv_mul_scaledBracketBump_two_le_of_le_scale (x := x)
    ((aux_hKernelShiftedScale_spaced γ i 1 1 j).1) hcurr
  calc
    |deriv (sMultiplier γ i j) x| ≤ C_derivativeDiagonalSquareRoot 2 *
        ((aux_sMultiplierScale γ i (j - 1))⁻¹ *
            scaledBracketBump 2 (aux_sMultiplierScale γ i (j - 1)) x +
          (aux_sMultiplierScale γ i j)⁻¹ *
            scaledBracketBump 2 (aux_sMultiplierScale γ i j) x) := hdiagonal x
    _ ≤ C_derivativeDiagonalSquareRoot 2 *
        ((aux_hKernelShiftedScale γ i 0 1 j)⁻¹ *
            scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 1 j) x +
          (aux_hKernelShiftedScale γ i 1 1 j)⁻¹ *
            scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) x) :=
      mul_le_mul_of_nonneg_left (add_le_add hprevBump hcurrBump)
        aux_C_derivativeDiagonalSquareRoot_two_nonneg
end Auto
