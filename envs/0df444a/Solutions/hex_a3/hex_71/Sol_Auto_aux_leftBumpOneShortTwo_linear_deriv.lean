-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_linear_deriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:10:30.163134+00:00
-- url     : https://prove2.me/submissions/1e04b79b-7fe0-41b4-9a90-c6142bc1e319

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
theorem _root_.solution (xi : ℝ) :
    deriv (fun y : ℝ => 2 * Real.pi * Complex.I * (y : ℂ)) xi =
      2 * Real.pi * Complex.I := by
  have hcast : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 xi := by
    simpa using
      (hasDerivAt_const xi Complex.ofRealCLM).clm_apply (hasDerivAt_id xi)
  simpa using (hcast.const_mul (2 * Real.pi * Complex.I)).deriv
end Auto
