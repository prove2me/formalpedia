-- Prove2me | solution 1 for PaperI.Split.w1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:52:21.837764+00:00
-- url     : https://prove2.me/submissions/8a9f695d-ff9c-49d7-a878-259e8751541e

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_71.hex_ce.Thm_PaperI_Split_lambdaE_nonneg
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
theorem _root_.solution (T : Triangle G) : 0 ≤ w1 G T := by
  rcases T with ⟨⟨i, j, k⟩, hik, hjk⟩ | ⟨⟨v, i, j⟩, hij, hi, hj⟩
  · simp [Split.w1]
  · refine div_nonneg (lambdaE_nonneg G ⟨(i, j), hij⟩) (sub_nonneg_of_le ?_)
    exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
end PaperI.Split
