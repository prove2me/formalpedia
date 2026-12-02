-- Prove2me | solution 1 for Besicovitch.Example.iUnion_cellHull_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:52.581946+00:00
-- url     : https://prove2.me/submissions/1ba92696-a070-4c70-8df6-478206bb2146

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Theorems.hex_fb.hex_2a.Thm_Besicovitch_Example_cellHull_subset
public import Theorems.hex_81.hex_c5.Thm_Besicovitch_Example_cell_subset_ball
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_ec.hex_31.Thm_Besicovitch_Example_mem_cell_cellIndex
public import Theorems.hex_64.hex_0a.Thm_Besicovitch_Example_tendsto_cellLength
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
theorem _root_.solution {U : Set ℝ} (hU : IsOpen U) : ⋃ n, cellHull n U = U := by
  refine subset_antisymm (iUnion_subset fun n ↦ cellHull_subset n U) fun x hx ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨n, hn⟩ := (tendsto_cellLength.eventually (gt_mem_nhds hε)).exists
  refine mem_iUnion.mpr ⟨n, ?_⟩
  simp only [cellHull, mem_iUnion, mem_setOf_eq, exists_prop]
  exact ⟨cellIndex n x,
    (cell_subset_ball n x).trans ((Metric.ball_subset_ball hn.le).trans hball),
    mem_cell_cellIndex n x⟩
end Besicovitch.Example
