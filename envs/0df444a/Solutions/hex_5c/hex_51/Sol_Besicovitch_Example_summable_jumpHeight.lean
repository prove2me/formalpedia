-- Prove2me | solution 1 for Besicovitch.Example.summable_jumpHeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:20.053903+00:00
-- url     : https://prove2.me/submissions/8113b391-8bab-4d8a-88fb-104487d72bf0

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_1e.hex_6c.Thm_Besicovitch_Example_cellLength_add_le
public import Theorems.hex_26.hex_f3.Thm_Besicovitch_Example_jumpHeight_nonneg
public import Theorems.hex_2a.hex_f8.Thm_Besicovitch_Example_jumpHeight_le_cellLength

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) : Summable fun m : ℕ ↦ jumpHeight (n + 1 + m) := by
  refine Summable.of_nonneg_of_le (fun m ↦ jumpHeight_nonneg _) (fun m ↦ ?_)
    (summable_geometric_two.mul_left (cellLength (n + 1)))
  calc jumpHeight (n + 1 + m) ≤ cellLength (n + 1 + m) := jumpHeight_le_cellLength _
    _ ≤ cellLength (n + 1) * (1 / 2) ^ m := cellLength_add_le _ _
end Besicovitch.Example
