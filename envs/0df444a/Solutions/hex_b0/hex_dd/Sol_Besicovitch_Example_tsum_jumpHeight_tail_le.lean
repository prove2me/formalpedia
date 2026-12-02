-- Prove2me | solution 1 for Besicovitch.Example.tsum_jumpHeight_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:36.982469+00:00
-- url     : https://prove2.me/submissions/76cf0fe2-27af-4d59-bd3d-9b20a24aa9d4

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_1e.hex_6c.Thm_Besicovitch_Example_cellLength_add_le
public import Theorems.hex_5c.hex_51.Thm_Besicovitch_Example_summable_jumpHeight

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) :
    ∑' m : ℕ, jumpHeight (n + 1 + m) ≤ 2 * cellLength (n + 1) / (n + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hbound : ∀ m : ℕ,
      jumpHeight (n + 1 + m) ≤ cellLength (n + 1) / (n + 1) * (1 / 2) ^ m := by
    intro m
    unfold jumpHeight
    have h1 : cellLength (n + 1 + m) ≤ cellLength (n + 1) * (1 / 2) ^ m := cellLength_add_le _ _
    have h2 : (n : ℝ) + 1 ≤ ((n + 1 + m : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    calc cellLength (n + 1 + m) / ((n + 1 + m : ℕ) : ℝ)
        ≤ cellLength (n + 1 + m) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_left (cellLength_pos _).le hn h2
      _ ≤ cellLength (n + 1) * (1 / 2) ^ m / ((n : ℝ) + 1) := by gcongr
      _ = cellLength (n + 1) / (n + 1) * (1 / 2) ^ m := by ring
  calc ∑' m : ℕ, jumpHeight (n + 1 + m)
      ≤ ∑' m : ℕ, cellLength (n + 1) / (n + 1) * (1 / 2) ^ m :=
        Summable.tsum_le_tsum hbound (summable_jumpHeight n) (summable_geometric_two.mul_left _)
    _ = cellLength (n + 1) / (n + 1) * 2 := by rw [tsum_mul_left, tsum_geometric_two]
    _ = 2 * cellLength (n + 1) / (n + 1) := by ring
end Besicovitch.Example
