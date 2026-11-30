-- Prove2me | solution 1 for Auto.constantThetaPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:25:48.186359+00:00
-- url     : https://prove2.me/submissions/7baff0c9-a6c0-4453-a767-1fa34a96e309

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
theorem _root_.solution (N : ℕ) (hN_two : 2 ≤ N) (hN_uni : N < N_uniPair) :
    C_thetaPrimitive N ≤ (2 : ℝ) ^ (5 * N + 21) ∧
    C_thetaPrimitive 2 ≤ (2 : ℝ) ^ 31 := by
  have _ := hN_two
  have _ := hN_uni
  constructor
  · rw [C_thetaPrimitive, C_uniPair, ← pow_add]
  · norm_num [C_thetaPrimitive, C_uniPair]
end Auto
