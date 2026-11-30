-- Prove2me | solution 1 for PaperI.Split.load_fubini
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:50:56.394364+00:00
-- url     : https://prove2.me/submissions/e50a3c54-0a4a-4e88-9643-8bbab7f6b47b

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_b0.hex_0f.Thm_PaperI_Split_card_cliqueEdges_in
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
theorem _root_.solution :
    (∑ e : CliqueEdge G, kappa G e)
      = ∑ v : G.ι, (((G.N v).card.choose 2 : ℝ) / (((G.N v).card : ℝ) - 1)) := by
  unfold Split.kappa;
  convert Finset.sum_comm using 2 ; simp +decide [ div_eq_mul_inv _ ];
  convert Finset.sum_filter ?_ ?_ using 1;
  rw [ Finset.sum_ite ] ; norm_num;
  erw [ card_cliqueEdges_in ] ; ring
end PaperI.Split
