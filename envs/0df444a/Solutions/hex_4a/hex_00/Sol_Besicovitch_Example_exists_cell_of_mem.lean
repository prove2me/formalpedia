-- Prove2me | solution 1 for Besicovitch.Example.exists_cell_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:34.289854+00:00
-- url     : https://prove2.me/submissions/1b7fe754-8516-40a0-b247-8b9cd396282f

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_37.hex_ae.Thm_Besicovitch_Example_mem_cell_iff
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
theorem _root_.solution {n : ℕ} {a b x : ℝ} (hx : x ∈ Ico a b) :
    ∃ k : Fin (cellCount n a b), x ∈ cell n (cellIndex n a + k) := by
  have hpos := cellLength_pos n
  have hlo : cellIndex n a ≤ cellIndex n x := Int.floor_mono (by gcongr; exact hx.1)
  have hhi : cellIndex n x ≤ cellIndex n b := Int.floor_mono (by gcongr; exact hx.2.le)
  refine ⟨⟨(cellIndex n x - cellIndex n a).toNat, ?_⟩, ?_⟩
  · unfold cellCount; omega
  · rw [mem_cell_iff]
    simp only
    rw [Int.toNat_of_nonneg (by omega)]
    ring
end Besicovitch.Example
