-- Prove2me | solution 1 for Besicovitch.Example.cellIndex_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:26.868947+00:00
-- url     : https://prove2.me/submissions/d3424422-f08d-4076-a55a-00da46eef5d5

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {n : ℕ} {x y : ℝ} (h : |x - y| < cellLength n) :
    |cellIndex n x - cellIndex n y| ≤ 1 := by
  unfold cellIndex
  have hpos := cellLength_pos n
  have hxy : |x / cellLength n - y / cellLength n| < 1 := by
    rw [← sub_div, abs_div, abs_of_pos hpos, div_lt_one hpos]; exact h
  rw [abs_lt] at hxy
  have h1 := Int.floor_le (x / cellLength n)
  have h2 := Int.lt_floor_add_one (x / cellLength n)
  have h3 := Int.floor_le (y / cellLength n)
  have h4 := Int.lt_floor_add_one (y / cellLength n)
  have hu : (⌊x / cellLength n⌋ : ℝ) < ⌊y / cellLength n⌋ + 2 := by linarith
  have hl : (⌊y / cellLength n⌋ : ℝ) < ⌊x / cellLength n⌋ + 2 := by linarith
  have hu' : ⌊x / cellLength n⌋ < ⌊y / cellLength n⌋ + 2 := by exact_mod_cast hu
  have hl' : ⌊y / cellLength n⌋ < ⌊x / cellLength n⌋ + 2 := by exact_mod_cast hl
  rw [abs_le]; omega
end Besicovitch.Example
