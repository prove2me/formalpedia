-- Prove2me | solution 1 for Besicovitch.Example.Icc_subset_biUnion_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:47.520159+00:00
-- url     : https://prove2.me/submissions/c4e5c0d2-95a8-427f-9ddb-fe199e1974fc

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_ec.hex_31.Thm_Besicovitch_Example_mem_cell_cellIndex


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (M : ℕ) :
    Icc (0 : ℝ) 1 ⊆ ⋃ i ∈ Finset.Icc (0 : ℤ) (cellIndex M 1), cell M i := by
  intro x hx
  have hpos := cellLength_pos M
  refine mem_iUnion₂.mpr ⟨cellIndex M x, ?_, mem_cell_cellIndex M x⟩
  rw [Finset.mem_Icc]
  unfold cellIndex
  exact ⟨Int.floor_nonneg.mpr (div_nonneg hx.1 hpos.le),
    Int.floor_mono (div_le_div_of_nonneg_right hx.2 hpos.le)⟩
end Besicovitch.Example
