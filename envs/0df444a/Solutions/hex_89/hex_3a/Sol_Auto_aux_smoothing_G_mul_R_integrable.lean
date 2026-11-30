-- Prove2me | solution 1 for Auto.aux_smoothing_G_mul_R_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:22:10.834413+00:00
-- url     : https://prove2.me/submissions/f4753ad3-cbd2-477a-8252-adff80750535

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_0d.hex_e7.Thm_Auto_aux_char_realRescaled_continuous
public import Theorems.hex_56.hex_62.Thm_Auto_aux_smoothing_rescaled_phi_norm_le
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
    Integrable (fun y : ℝ => aux_smoothing_G b y * aux_smoothing_R b ell (x - y)) := by
  apply (aux_smoothing_G_integrable b).mul_bdd
  · dsimp [aux_smoothing_R]
    exact ((aux_char_realRescaled_continuous _ _ b.phi0.continuous).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [] with y
    dsimp [aux_smoothing_R]
    exact aux_smoothing_rescaled_phi_norm_le b ((2 : ℝ) ^ ell) (x - y)
end Auto
