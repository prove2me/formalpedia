-- Prove2me | solution 1 for PaperI.Split.feasiblePacking_w1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:00:40.173224+00:00
-- url     : https://prove2.me/submissions/09d3d4a4-ee1d-44f2-ba02-e88f89af74d4

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_69.hex_d4.Thm_PaperI_Split_w1_nonneg
public import Theorems.hex_e4.hex_c7.Thm_PaperI_Split_cliqueEdge_load_eq
public import Theorems.hex_51.hex_80.Thm_PaperI_Split_crossEdge_load_le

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
theorem _root_.solution : FeasiblePacking G (w1 G) := by
  refine ⟨w1_nonneg G, ?_⟩
  intro e
  cases e with
  | inl e => rw [cliqueEdge_load_eq G e]; exact min_le_right _ _
  | inr e => exact crossEdge_load_le G e
end PaperI.Split
