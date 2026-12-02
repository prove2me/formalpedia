-- Prove2me | solution 1 for UnitaryProducts.PaperProof.rounded_cell_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:39:57.871496+00:00
-- url     : https://prove2.me/submissions/daa05963-2938-44c6-a9dc-3ecd2b1e6974

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry

set_option autoImplicit true
@[expose] public section
public section
open Set Real
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (t : ℝ) (j : ℤ) :
    clock t = j ↔ -(1 / 2 : ℝ) ≤ t - j ∧ t - j < 1 / 2 := by
  rw [clock, Int.floor_eq_iff]
  constructor
  · intro h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
end UnitaryProducts.PaperProof
