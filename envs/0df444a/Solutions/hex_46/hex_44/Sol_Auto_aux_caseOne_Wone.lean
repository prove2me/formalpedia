-- Prove2me | solution 1 for Auto.aux_caseOne_Wone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:50:06.680421+00:00
-- url     : https://prove2.me/submissions/b5602d7b-ee2b-4afb-aa6b-ef54e2ac7dc7

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (w0 w1 : ℝ) :
    W (1 : Fin 2) (w0 - w1, w0 + w1) =
      (Real.sqrt 2 * w0, Real.sqrt 2 * w1) := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  ext
  · apply (div_eq_iff (ne_of_gt hsqrt)).2
    change ((w0 - w1) + (w0 + w1)) = Real.sqrt 2 * w0 * Real.sqrt 2
    calc
      (w0 - w1) + (w0 + w1) = 2 * w0 := by ring
      _ = (Real.sqrt 2)^2 * w0 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ = Real.sqrt 2 * w0 * Real.sqrt 2 := by ring
  · apply (div_eq_iff (ne_of_gt hsqrt)).2
    change (-(w0 - w1) + (w0 + w1)) = Real.sqrt 2 * w1 * Real.sqrt 2
    calc
      -(w0 - w1) + (w0 + w1) = 2 * w1 := by ring
      _ = (Real.sqrt 2)^2 * w1 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ = Real.sqrt 2 * w1 * Real.sqrt 2 := by ring
end Auto
