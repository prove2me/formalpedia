-- Prove2me | solution 1 for PaperI.Split.packingValues_bddAbove
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:55:03.316248+00:00
-- url     : https://prove2.me/submissions/c0bfd112-cc97-4189-9cd8-33dd789dd924

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_7c.hex_68.Thm_PaperI_Split_packing_le_card

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution : BddAbove (packingValues G) := by
  refine ⟨(Fintype.card (Triangle G) : ℝ), ?_⟩
  rintro s ⟨w, hw, rfl⟩
  exact packing_le_card G hw
end PaperI.Split
