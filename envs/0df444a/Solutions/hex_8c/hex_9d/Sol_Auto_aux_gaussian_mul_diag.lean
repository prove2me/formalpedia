-- Prove2me | solution 1 for Auto.aux_gaussian_mul_diag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:07.948013+00:00
-- url     : https://prove2.me/submissions/65761850-8210-4f3b-ad20-6ad9664a4766

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (a b x : ℝ) :
    (Auto.gaussian (a * x) *
      Auto.gaussian (b * (-x)) : ℂ) =
      (Auto.gaussian (Real.sqrt (a ^ 2 + b ^ 2) * x) : ℂ) := by
  norm_cast
  unfold Auto.gaussian
  rw [← Real.exp_add]
  congr 1
  have hsqrt : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 :=
    Real.sq_sqrt (by positivity)
  calc
    -Real.pi * (a * x) ^ 2 + -Real.pi * (b * -x) ^ 2 =
        -Real.pi * ((a ^ 2 + b ^ 2) * x ^ 2) := by ring
    _ = -Real.pi * (Real.sqrt (a ^ 2 + b ^ 2) ^ 2 * x ^ 2) := by rw [hsqrt]
    _ = -Real.pi * (Real.sqrt (a ^ 2 + b ^ 2) * x) ^ 2 := by ring
end Auto
