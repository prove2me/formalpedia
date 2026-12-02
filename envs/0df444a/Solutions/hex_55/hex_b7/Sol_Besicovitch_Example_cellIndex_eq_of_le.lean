-- Prove2me | solution 1 for Besicovitch.Example.cellIndex_eq_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:47.399049+00:00
-- url     : https://prove2.me/submissions/f2276e5b-e8b4-4523-aeb5-128120dcf3b0

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_9b.hex_f9.Thm_Besicovitch_Example_cellLength_eq_mul

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {j n : ℕ} (hjn : j ≤ n) {x y : ℝ}
    (h : cellIndex n x = cellIndex n y) : cellIndex j x = cellIndex j y := by
  unfold cellIndex at *
  have hcell := cellLength_eq_mul hjn
  have key : ∀ z : ℝ,
      z / cellLength j = z / cellLength n / ((2 ^ (n ^ 2 - j ^ 2) : ℕ) : ℝ) :=
    fun z ↦ by rw [hcell, div_mul_eq_div_div]
  rw [key x, key y, Int.floor_div_natCast, Int.floor_div_natCast, h]
end Besicovitch.Example
