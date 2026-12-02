-- Prove2me | solution 1 for Besicovitch.Example.card_Icc_cellIndex_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:48.057779+00:00
-- url     : https://prove2.me/submissions/139863e6-f36a-405d-9554-e0ca042ca250

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (M : ℕ) :
    ((Finset.Icc (0 : ℤ) (cellIndex M 1)).card : ℝ) ≤ 1 / cellLength M + 1 := by
  have hpos := cellLength_pos M
  have h0 : 0 ≤ cellIndex M 1 := Int.floor_nonneg.mpr (by positivity)
  have hcard : ((Finset.Icc (0 : ℤ) (cellIndex M 1)).card : ℤ) = cellIndex M 1 + 1 := by
    rw [Int.card_Icc, sub_zero, Int.toNat_of_nonneg (by omega)]
  have hle : (cellIndex M 1 : ℝ) ≤ 1 / cellLength M := Int.floor_le _
  have hcardR : ((Finset.Icc (0 : ℤ) (cellIndex M 1)).card : ℝ) = cellIndex M 1 + 1 := by
    exact_mod_cast hcard
  linarith
end Besicovitch.Example
