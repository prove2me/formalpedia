-- Prove2me | solution 1 for PaperI.Split.card_triIn_through_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:53:27.119268+00:00
-- url     : https://prove2.me/submissions/38693104-7f9a-46b9-8bc5-cc02bde9e848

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
theorem _root_.solution (S : Finset (Fin G.p)) (e : CliqueEdge G)
    (he : e.val.1 ∈ S ∧ e.val.2 ∈ S) :
    (Finset.univ.filter (fun t : CliqueTri G =>
        edgeMem G (Sum.inl e) (Sum.inl t) ∧
          (t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S))).card = S.card - 2 := by
  convert Finset.card_image_of_injOn _;
  rotate_left;
  rotate_left;
  exact { x : Fin G.p // x ∈ S \ { e.val.1, e.val.2 } };
  exact Finset.univ;
  use fun x => ⟨ ( if x.val < e.val.1 then ( x.val, e.val.1, e.val.2 ) else if x.val < e.val.2 then ( e.val.1, x.val, e.val.2 ) else ( e.val.1, e.val.2, x.val ) ), by
    have hx := x.2
    have h12 : e.val.1 < e.val.2 := e.2
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    split_ifs with h1 h2
    · exact ⟨h1, h12⟩
    · exact ⟨lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hx.2.1), h2⟩
    · exact ⟨h12, lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hx.2.2)⟩ ⟩
  all_goals generalize_proofs at *;
  exact instDecidableEqOfLawfulBEq;
  · intro x hx y hy; simp +decide [ Fin.ext_iff ] at *;
    grind;
  · ext ⟨ t, ht ⟩ ; simp +decide [ Split.edgeMem ] ;
    grind;
  · simp +decide [ Finset.card_sdiff, * ];
    rw [ Finset.card_insert_of_notMem, Finset.card_singleton ] ; aesop
end PaperI.Split
