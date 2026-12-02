-- Prove2me | solution 1 for Besicovitch.Example.cellHull_subset_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:46.11265+00:00
-- url     : https://prove2.me/submissions/ff85f4e0-a372-498c-8f6a-a410c63ee6f8

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Theorems.hex_12.hex_37.Thm_Besicovitch_Example_cell_subset_of_mem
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
theorem _root_.solution (n : ℕ) (U : Set ℝ) : cellHull n U ⊆ cellHull (n + 1) U := by
  intro x hx
  simp only [cellHull, mem_iUnion, mem_setOf_eq, exists_prop] at hx ⊢
  obtain ⟨i, hi, hx⟩ := hx
  exact ⟨cellIndex (n + 1) x,
    (cell_subset_of_mem (Nat.le_succ n) (mem_cell_cellIndex _ _) hx).trans hi,
    mem_cell_cellIndex _ _⟩
end Besicovitch.Example
