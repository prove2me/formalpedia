-- Prove2me | solution 1 for Auto.aux_planeRescale_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:34:01.992577+00:00
-- url     : https://prove2.me/submissions/51a83584-ba56-4062-819e-5e565b9b5c0b

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_06.hex_0d.Thm_Auto_aux_memW0_const_mul_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (Psi : RealPlane → ℝ) (hPsi : MemW0 Psi)
    {t : ℝ} (ht : 0 < t) : MemW0 (aux_planeRescale t Psi) := by
  let e : RealPlane ≃L[ℝ] RealPlane :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 t⁻¹ (inv_ne_zero ht.ne'))
  have hcomp : MemW0 (Psi ∘ e) := aux_memW0_comp_continuousLinearEquiv hPsi e
  have hscale : 0 ≤ t⁻¹ ^ 2 := sq_nonneg _
  have h := aux_memW0_const_mul_nonneg hcomp (t⁻¹ ^ 2) hscale
  convert h using 1
  funext v
  change t⁻¹ ^ 2 * Psi (t⁻¹ * v.1, t⁻¹ * v.2) = t⁻¹ ^ 2 * Psi (t⁻¹ • v)
  congr 2
end Auto
