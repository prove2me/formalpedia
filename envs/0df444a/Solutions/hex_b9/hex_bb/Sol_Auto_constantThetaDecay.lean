-- Prove2me | solution 1 for Auto.constantThetaDecay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:51:17.61055+00:00
-- url     : https://prove2.me/submissions/2cd5388c-fbb9-449f-b28d-45ca43ad9381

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
theorem _root_.solution (N : ℕ) (hN_one : 1 ≤ N) (hN_three : N ≤ 3) :
    C_thetaDecay N ≤ (2 : ℝ) ^ (2 * N + 17) := by
  have _ := hN_one
  have _ := hN_three
  rw [C_thetaDecay, C_uniPair, ← pow_add]
end Auto
