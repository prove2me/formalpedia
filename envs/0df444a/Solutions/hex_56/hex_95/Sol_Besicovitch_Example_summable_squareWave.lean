-- Prove2me | solution 1 for Besicovitch.Example.summable_squareWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:59:34.465393+00:00
-- url     : https://prove2.me/submissions/71b53979-366d-4320-ae87-c0144df974f9

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_2a.hex_f8.Thm_Besicovitch_Example_jumpHeight_le_cellLength
public import Theorems.hex_b8.hex_ad.Thm_Besicovitch_Example_abs_squareWave
public import Theorems.hex_74.hex_31.Thm_Besicovitch_Example_cellLength_succ_le_geom

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (x : ℝ) : Summable fun n : ℕ ↦ squareWave (n + 1) x := by
  refine Summable.of_norm_bounded summable_geometric_two fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_squareWave]
  exact (jumpHeight_le_cellLength _).trans (cellLength_succ_le_geom n)
end Besicovitch.Example
