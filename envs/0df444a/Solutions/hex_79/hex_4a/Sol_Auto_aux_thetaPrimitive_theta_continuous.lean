-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_theta_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:04:12.97314+00:00
-- url     : https://prove2.me/submissions/fe80af7e-f0d5-4124-ad6e-f76092f41e8d

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Continuous (windowBasedBumpFunctions.theta b) := by
  unfold windowBasedBumpFunctions.theta aux_realRescaled
  exact b.phi0.continuous.sub
    (continuous_const.mul (b.phi0.continuous.comp (continuous_const.mul continuous_id)))
end Auto
