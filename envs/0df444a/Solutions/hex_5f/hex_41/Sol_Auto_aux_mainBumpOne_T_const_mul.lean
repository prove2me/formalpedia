-- Prove2me | solution 1 for Auto.aux_mainBumpOne_T_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:35:15.023274+00:00
-- url     : https://prove2.me/submissions/a9f87fb0-fb1a-458a-86c6-c37b3346c3a0

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (c : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) :
    Auto.aux_sd_T (fun x ↦ c * f x) =
      fun x ↦ c * Auto.aux_sd_T f x := by
  funext x
  have hdiff : DifferentiableAt ℝ (fun y : ℝ => y * f y) x := by
    exact ((contDiff_id.mul hf).contDiffAt).differentiableAt (by norm_num)
  unfold Auto.aux_sd_T
  rw [show (fun y : ℝ => y * (c * f y)) = fun y => c * (y * f y) by
      funext y
      ring]
  rw [deriv_const_mul c hdiff]
end Auto
