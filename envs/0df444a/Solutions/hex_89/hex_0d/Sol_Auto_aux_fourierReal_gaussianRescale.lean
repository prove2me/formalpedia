-- Prove2me | solution 1 for Auto.aux_fourierReal_gaussianRescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:29:00.925363+00:00
-- url     : https://prove2.me/submissions/2bb600dd-037d-4f6d-84a7-201318c09fe7

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier
public import Theorems.hex_fb.hex_cc.Thm_Auto_gaussianRescale_fourier


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (t : ℝ) (ht : 0 < t) (ξ : ℝ) :
    aux_fourierReal (gaussianRescale t) ξ =
      (Auto.gaussian (t * ξ) : ℂ) := by
  rw [aux_fourierReal_eq_fourier]
  exact congrFun (gaussianRescale_fourier t ht) ξ
end Auto
