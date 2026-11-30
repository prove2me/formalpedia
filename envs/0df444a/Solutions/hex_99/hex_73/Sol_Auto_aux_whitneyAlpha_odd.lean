-- Prove2me | solution 1 for Auto.aux_whitneyAlpha_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:59:04.786147+00:00
-- url     : https://prove2.me/submissions/e8cf40f2-b761-4b68-b07f-ac07135eeef2

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (a : ℤ → ℝ) (j : ℤ) :
    aux_whitneyAlpha a (2 * j + 1) = (2 : ℝ) ^ (5 : ℤ) * a j := by
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  rw [aux_whitneyAlpha, if_neg (by omega : ¬ (2 * j + 1) % 2 = 0)]
  congr 2
  omega
end Auto
