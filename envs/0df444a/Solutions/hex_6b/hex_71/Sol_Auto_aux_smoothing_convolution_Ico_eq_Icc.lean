-- Prove2me | solution 1 for Auto.aux_smoothing_convolution_Ico_eq_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:08:16.051135+00:00
-- url     : https://prove2.me/submissions/d45d31d7-f264-4c5f-85f1-c151e3de25d8

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_d6.hex_5f.Thm_Auto_aux_smoothing_indicator_Ico_ae_eq_Icc

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (g : ℝ → ℝ) :
    aux_realConvolution (aux_indicator (Set.Ico (0 : ℝ) 1)) g =
      aux_realConvolution (aux_indicator (Set.Icc (0 : ℝ) 1)) g := by
  funext x
  unfold aux_realConvolution
  apply integral_congr_ae
  filter_upwards [aux_smoothing_indicator_Ico_ae_eq_Icc] with y hy
  rw [hy]
end Auto
