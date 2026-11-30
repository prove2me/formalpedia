-- Prove2me | solution 1 for PaperI.Split.card_triangles_through_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:55:24.429597+00:00
-- url     : https://prove2.me/submissions/fea61388-03ea-4e36-bf57-294c2eb2f00e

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
theorem _root_.solution (e : CliqueEdge G) :
    (Finset.univ.filter (fun T : CliqueTri G => edgeMem G (Sum.inl e) (Sum.inl T))).card
      = G.p - 2 := by
  convert Set.ncard_eq_toFinset_card' ( { T : Fin G.p × Fin G.p × Fin G.p | ( e.val.1 ∈ ({ T.1, T.2.1, T.2.2 } : Finset ( Fin G.p )) ∧ e.val.2 ∈ ({ T.1, T.2.1, T.2.2 } : Finset ( Fin G.p )))
        ∧ T.1 < T.2.1 ∧ T.2.1 < T.2.2 } ) using 1;
  · rw [ ← Set.ncard_coe_finset ];
    fapply Set.ncard_congr;
    use fun a ha => a.val;
    · unfold Split.edgeMem; aesop;
    · exact fun a b _ _ h => Subtype.ext h;
    · simp +decide [ Split.edgeMem ];
      grind;
  · rw [ eq_comm ];
    convert Finset.card_image_of_injective _ ( show Function.Injective ( fun k : Fin G.p => if k < e.val.1 then ( k, e.val.1, e.val.2 ) else if k < e.val.2 then ( e.val.1, k, e.val.2 ) else ( e.val.1, e.val.2, k ) ) from ?_ ) using 2;
    any_goals exact Finset.univ \ { e.val.1, e.val.2 };
    · obtain ⟨⟨i, j⟩, hij⟩ := e
      ext ⟨a, b, c⟩
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
      simp only at hij ⊢
      constructor
      · rintro ⟨⟨hi, hj⟩, hab, hbc⟩
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
        all_goals first
          | (exfalso; simp only [Fin.lt_def] at *; omega)
          | (refine ⟨c, ⟨?_, ?_⟩, ?_⟩ <;> grind)
          | (refine ⟨b, ⟨?_, ?_⟩, ?_⟩ <;> grind)
          | (refine ⟨a, ⟨?_, ?_⟩, ?_⟩ <;> grind)
      · rintro ⟨k, ⟨hki, hkj⟩, hk⟩
        split_ifs at hk with h1 h2 <;> simp only [Prod.mk.injEq] at hk <;>
          obtain ⟨rfl, rfl, rfl⟩ := hk <;> grind
    · simp +decide [ Finset.card_sdiff, Finset.card_singleton, Finset.card_univ, e.2.ne ];
    · intro a b; aesop
end PaperI.Split
