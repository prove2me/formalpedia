-- Prove2me | solution 1 for Auto.aux_diagonal_convolution_eq_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:09.81539+00:00
-- url     : https://prove2.me/submissions/95abfde4-ee9e-433d-b890-a0a2913c5e80

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_f3.hex_6b.Thm_Auto_MemW0_aux_memW0_slice_of_addHaar
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    {F : RealPlane → ℝ} (hF : MemW0 F)
    (hzero : ∀ x : ℝ, (∫ q : ℝ, F (x, q)) = 0)
    {rho : ℝ → ℝ} (x y : ℝ)
    (hA : Integrable (fun q : ℝ => F (x, q) * rho (y - q))) :
    (∫ q : ℝ, F (x, q) * rho (y - q)) =
      ∫ q : ℝ, F (x, q) * (rho (y - q) - rho y) := by
  have hFslice_mem : MemW0 (fun q : ℝ => F (x, q)) :=
    hF.aux_memW0_slice_of_addHaar x
  have hFslice : Integrable (fun q : ℝ => F (x, q)) :=
    Auto.aux_memW0_integrable_of_addHaar hFslice_mem
  have hB : Integrable (fun q : ℝ => F (x, q) * rho y) := hFslice.mul_const _
  have hBzero : (∫ q : ℝ, F (x, q) * rho y) = 0 := by
    rw [integral_mul_const, hzero x, zero_mul]
  calc
    (∫ q : ℝ, F (x, q) * rho (y - q)) =
        (∫ q : ℝ, F (x, q) * rho (y - q)) -
          ∫ q : ℝ, F (x, q) * rho y := by rw [hBzero, sub_zero]
    _ = ∫ q : ℝ, F (x, q) * rho (y - q) - F (x, q) * rho y :=
      (integral_sub hA hB).symm
    _ = ∫ q : ℝ, F (x, q) * (rho (y - q) - rho y) := by
      apply integral_congr_ae
      filter_upwards [] with q
      ring
end Auto
