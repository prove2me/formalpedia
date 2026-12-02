-- Prove2me | solution 1 for Besicovitch.Example.cellLength_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:23.058433+00:00
-- url     : https://prove2.me/submissions/6fe65cc4-e8f6-42e0-8389-9cd0dcd77ac3

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {j n : ℕ} (h : j ≤ n) :
    cellLength j = cellLength n * ((2 ^ (n ^ 2 - j ^ 2) : ℕ) : ℝ) := by
  have hle : j ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h 2
  obtain ⟨d, hd⟩ : ∃ d, n ^ 2 = j ^ 2 + d := ⟨n ^ 2 - j ^ 2, by omega⟩
  unfold cellLength
  rw [hd, Nat.add_sub_cancel_left, pow_add]
  push_cast
  rw [mul_assoc, ← mul_pow]
  norm_num
end Besicovitch.Example
