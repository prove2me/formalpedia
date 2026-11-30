-- Prove2me | solution 1 for PaperI.Split.sum_term_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:51:01.298885+00:00
-- url     : https://prove2.me/submissions/987272e8-6f6d-4703-86e2-d78b931a35fa

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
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
    (∑ v : G.ι, (((G.N v).card.choose 2 : ℝ) / (((G.N v).card : ℝ) - 1)))
      = (bge2 G : ℝ) / 2 := by
  rw [ Split.bge2, Nat.cast_sum, Finset.sum_div _ _ _ ];
  rw [ Finset.sum_filter, ← Finset.sum_congr rfl ];
  intro v hv; split_ifs <;> simp_all +decide [ Nat.choose_two_right ] ;
  · rw [ Nat.cast_div, Nat.cast_mul, Nat.cast_sub ] <;> norm_num;
    · rw [ eq_div_iff ] <;> linarith [ show ( # ( G.N v ) : ℝ ) ≥ 2 by norm_cast ];
    · exact Finset.card_pos.mp ( pos_of_gt ‹_› );
    · exact even_iff_two_dvd.mp ( Nat.even_mul_pred_self _ );
end PaperI.Split
