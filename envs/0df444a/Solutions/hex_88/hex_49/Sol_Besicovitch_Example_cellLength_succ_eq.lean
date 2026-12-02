-- Prove2me | solution 1 for Besicovitch.Example.cellLength_succ_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:49.813153+00:00
-- url     : https://prove2.me/submissions/7ef95a8f-ef8f-4940-8da2-d8334b122a48

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (M : ℕ) :
    cellLength (M + 1) = cellLength M * (1 / 2) ^ (2 * M + 1) := by
  unfold cellLength; rw [← pow_add]; congr 1; ring
end Besicovitch.Example
