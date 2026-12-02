-- Prove2me | solution 1 for Besicovitch.Example.abs_sub_lt_of_adjacent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:53.708655+00:00
-- url     : https://prove2.me/submissions/3c19f677-92d0-4c94-8a43-cc03035e396d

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
theorem _root_.solution {n : ℕ} {x y : ℝ}
    (h : cellIndex n y = cellIndex n x + 1 ∨ cellIndex n x = cellIndex n y + 1) :
    |x - y| < 2 * cellLength n := by
  unfold cellIndex at h
  have hpos := cellLength_pos n
  have h1 := Int.floor_le (x / cellLength n)
  have h2 := Int.lt_floor_add_one (x / cellLength n)
  have h3 := Int.floor_le (y / cellLength n)
  have h4 := Int.lt_floor_add_one (y / cellLength n)
  have key : |x - y| = |x / cellLength n - y / cellLength n| * cellLength n := by
    rw [← sub_div, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']
  have hlt : |x / cellLength n - y / cellLength n| < 2 := by
    rw [abs_lt]
    rcases h with h | h
    · have : (⌊y / cellLength n⌋ : ℝ) = ⌊x / cellLength n⌋ + 1 := by exact_mod_cast h
      constructor <;> linarith
    · have : (⌊x / cellLength n⌋ : ℝ) = ⌊y / cellLength n⌋ + 1 := by exact_mod_cast h
      constructor <;> linarith
  rw [key]
  exact mul_lt_mul_of_pos_right hlt hpos
end Besicovitch.Example
