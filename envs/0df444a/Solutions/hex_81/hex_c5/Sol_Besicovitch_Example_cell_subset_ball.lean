-- Prove2me | solution 1 for Besicovitch.Example.cell_subset_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:44.833895+00:00
-- url     : https://prove2.me/submissions/bab05c29-9812-4a4c-a678-d69c5f21b16d

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_ec.hex_31.Thm_Besicovitch_Example_mem_cell_cellIndex
attribute [local simp] Besicovitch.Example.graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) (x : ℝ) :
    cell n (cellIndex n x) ⊆ Metric.ball x (cellLength n) := by
  intro y hy
  have hx := mem_cell_cellIndex n x
  simp only [cell, mem_Ico] at hx hy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith
end Besicovitch.Example
