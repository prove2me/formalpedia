-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_planeRescale_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:38:37.050374+00:00
-- url     : https://prove2.me/submissions/86d1d04b-c6c0-419f-a12c-800924fc90d3

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_06.hex_0d.Thm_Auto_aux_memW0_const_mul_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (Psi : RealPlane → ℝ) (hPsi : MemW0 Psi) {t : ℝ} (ht : 0 < t) :
    MemW0 (aux_planeRescale t Psi) := by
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
