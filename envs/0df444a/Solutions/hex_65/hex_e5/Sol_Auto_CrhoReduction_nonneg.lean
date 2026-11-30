-- Prove2me | solution 1 for Auto.CrhoReduction_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:00:30.391663+00:00
-- url     : https://prove2.me/submissions/920692d4-3ad0-4deb-96e8-a2bf7bf7f776

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_ef.hex_9f.Thm_Auto_rho_cmean_nonneg
public import Theorems.hex_36.hex_58.Thm_Auto_rho_cfour_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution : 0 ≤ C_rhoKernelsReduction := by
  unfold C_rhoKernelsReduction
  exact mul_nonneg (by positivity)
    (add_nonneg (rho_cmean_nonneg 2) (rho_cfour_nonneg 2))
end Auto
