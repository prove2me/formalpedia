-- Prove2me | solution 1 for Auto.aux_smoothing_G_mul_rescaled_theta_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:31:21.440178+00:00
-- url     : https://prove2.me/submissions/31ef9eeb-36ef-4138-ad04-2fec4b4d1b3a

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_9c.hex_79.Thm_Auto_aux_smoothing_rescaled_theta_continuous
public import Theorems.hex_62.hex_3e.Thm_Auto_aux_smoothing_rescaled_theta_norm_le
public import Theorems.hex_d8.hex_c0.Thm_Auto_aux_smoothing_G_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (ell : ℤ) (x : ℝ) :
    Integrable (fun y : ℝ => aux_smoothing_G b y *
      aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b) (x - y)) := by
  apply (aux_smoothing_G_integrable b).mul_bdd
  · exact ((aux_smoothing_rescaled_theta_continuous b ell).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [] with y
    exact aux_smoothing_rescaled_theta_norm_le b ell (x - y)
end Auto
