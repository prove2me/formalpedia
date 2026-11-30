-- Prove2me | solution 1 for Auto.aux_phiThreeBC.C_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:02:36.554303+00:00
-- url     : https://prove2.me/submissions/9422ccc1-b612-4e3f-9510-fe5551a2f6ac

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_70.hex_cb.Thm_Auto_aux_phiThreeBC_theta_formula

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeBC
theorem _root_.solution (b : windowBasedBumpFunctions) : C b = fun x => F b x - F b (2*x) := by
  funext x
  exact theta_formula b x
end Auto.aux_phiThreeBC
