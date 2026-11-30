-- Prove2me | solution 1 for PaperI.Split.packing_le_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:53:34.61443+00:00
-- url     : https://prove2.me/submissions/b459ecef-e823-4716-b09c-57d2fc9b1ed4

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_0b.hex_29.Thm_PaperI_Split_weight_le_one
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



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
theorem _root_.solution {w : Triangle G → ℝ} (hw : FeasiblePacking G w) :
    (∑ T, w T) ≤ (Fintype.card (Triangle G) : ℝ) := by
  calc (∑ T, w T) ≤ ∑ _T : Triangle G, (1 : ℝ) :=
        Finset.sum_le_sum (fun T _ => weight_le_one G hw T)
    _ = (Fintype.card (Triangle G) : ℝ) := by simp [Finset.card_univ]
end PaperI.Split
