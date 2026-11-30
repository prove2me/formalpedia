-- Prove2me | solution 1 for Auto.aux_deriv_sMultiplier_bound_orientation_zero_of_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:19.527931+00:00
-- url     : https://prove2.me/submissions/b13eac12-170d-43ad-9f8a-d35faba63a9b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_93.hex_6a.Thm_Auto_aux_inv_mul_scaledBracketBump_two_le_of_le_scale
public import Theorems.hex_02.hex_ff.Thm_Auto_aux_sqrt_sq_add_sq_between_max_and_two_mul_max
public import Theorems.hex_74.hex_14.Thm_Auto_aux_hKernelMaxScale_spaced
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
    (horientation : γ.orientation i = 0)
    (hdiagonal : ∀ x : ℝ,
      |deriv (sMultiplier γ i j) x| ≤ C_derivativeDiagonalSquareRoot 2 *
        ((aux_sMultiplierScale γ i (j - 1))⁻¹ *
            scaledBracketBump 2 (aux_sMultiplierScale γ i (j - 1)) x +
          (aux_sMultiplierScale γ i j)⁻¹ *
            scaledBracketBump 2 (aux_sMultiplierScale γ i j) x)) :
    ∀ x : ℝ, |deriv (sMultiplier γ i j) x| ≤ C_derivativeDiagonalSquareRoot 2 *
      ((aux_hKernelMaxScale γ i 0 j)⁻¹ *
          scaledBracketBump 2 (aux_hKernelMaxScale γ i 0 j) x +
        (aux_hKernelMaxScale γ i 1 j)⁻¹ *
          scaledBracketBump 2 (aux_hKernelMaxScale γ i 1 j) x) := by
  intro x
  have hprev :
      aux_hKernelMaxScale γ i 0 j ≤ aux_sMultiplierScale γ i (j - 1) := by
    simpa [aux_hKernelMaxScale, aux_hKernelShiftedScale, aux_sMultiplierScale,
      horientation] using
      (aux_sqrt_sq_add_sq_between_max_and_two_mul_max
        ((γ.scales_spaced i 0 (j - 1)).1).le
        ((γ.scales_spaced i 1 (j - 1)).1).le).1
  have hcurr :
      aux_hKernelMaxScale γ i 1 j ≤ aux_sMultiplierScale γ i j := by
    simpa [aux_hKernelMaxScale, aux_hKernelShiftedScale, aux_sMultiplierScale,
      horientation] using
      (aux_sqrt_sq_add_sq_between_max_and_two_mul_max
        ((γ.scales_spaced i 0 j).1).le
        ((γ.scales_spaced i 1 j).1).le).1
  have hprevBump := aux_inv_mul_scaledBracketBump_two_le_of_le_scale (x := x)
    ((aux_hKernelMaxScale_spaced γ i 0 j).1) hprev
  have hcurrBump := aux_inv_mul_scaledBracketBump_two_le_of_le_scale (x := x)
    ((aux_hKernelMaxScale_spaced γ i 1 j).1) hcurr
  calc
    |deriv (sMultiplier γ i j) x| ≤ C_derivativeDiagonalSquareRoot 2 *
        ((aux_sMultiplierScale γ i (j - 1))⁻¹ *
            scaledBracketBump 2 (aux_sMultiplierScale γ i (j - 1)) x +
          (aux_sMultiplierScale γ i j)⁻¹ *
            scaledBracketBump 2 (aux_sMultiplierScale γ i j) x) := hdiagonal x
    _ ≤ C_derivativeDiagonalSquareRoot 2 *
        ((aux_hKernelMaxScale γ i 0 j)⁻¹ *
            scaledBracketBump 2 (aux_hKernelMaxScale γ i 0 j) x +
          (aux_hKernelMaxScale γ i 1 j)⁻¹ *
            scaledBracketBump 2 (aux_hKernelMaxScale γ i 1 j) x) :=
      mul_le_mul_of_nonneg_left (add_le_add hprevBump hcurrBump)
        aux_C_derivativeDiagonalSquareRoot_two_nonneg
end Auto
