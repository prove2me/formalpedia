-- Prove2me | solution 1 for PaperI.Split.sum_y_total
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:55:06.826183+00:00
-- url     : https://prove2.me/submissions/f99f3fba-4997-48c9-afc8-c481da728acd

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_28.hex_a1.Thm_PaperI_Split_card_triIn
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
theorem _root_.solution (S : Finset (Fin G.p)) (α γ : ℝ) :
    (∑ t : CliqueTri G, (if (t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S) then α else γ))
      = α * (S.card.choose 3 : ℝ) + γ * ((G.p.choose 3 : ℝ) - (S.card.choose 3 : ℝ)) := by
  rw [ ← card_triIn G S ] at * ; simp_all +decide [ Finset.sum_ite ];
  rw [ show ( Finset.univ.filter fun x : CliqueTri G => ( x.val.1 ∈ S → x.val.2.1 ∈ S → x.val.2.2 ∉ S ) ) = Finset.univ \ ( Finset.univ.filter fun x : CliqueTri G => ( x.val.1 ∈ S ∧ x.val.2.1 ∈ S ∧ x.val.2.2 ∈ S ) ) by ext; aesop, Finset.card_sdiff ] ; norm_num;
  rw [ Nat.cast_sub ];
  · rw [ show Fintype.card G.CliqueTri = Nat.choose G.p 3 from ?_ ] ; ring!;
    convert card_triIn G ( Finset.univ : Finset ( Fin G.p ) ) using 1;
    · simp +decide [ Fintype.card_subtype ];
    · simp +decide [ Finset.card_univ ];
  · exact Finset.card_le_univ _
end PaperI.Split
