-- Prove2me | solution 1 for PaperI.Split.card_cliqueEdges_in
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:44:00.97414+00:00
-- url     : https://prove2.me/submissions/552c4213-e399-494f-99ca-b67a55af1d30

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
theorem _root_.solution (S : Finset (Fin G.p)) :
    (Finset.univ.filter
        (fun e : CliqueEdge G => e.val.1 ∈ S ∧ e.val.2 ∈ S)).card
      = S.card.choose 2 := by
  have h_pairs : Finset.card (Finset.filter (fun e : Fin G.p × Fin G.p => e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S) (Finset.univ : Finset (Fin G.p × Fin G.p))) = Nat.choose (Finset.card S) 2 := by
    have h_pairs : Finset.card (Finset.filter (fun e : Fin G.p × Fin G.p => e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S) (Finset.univ : Finset (Fin G.p × Fin G.p))) = Finset.card (Finset.powersetCard 2 S) := by
      refine' Finset.card_bij ( fun e he => { e.1, e.2 } ) _ _ _;
      · grind;
      · simp +contextual [ Finset.Subset.antisymm_iff, Finset.subset_iff ];
        grind;
      · simp +decide [ Finset.mem_powersetCard ];
        intro b hb hb'; rw [ Finset.card_eq_two ] at hb'; obtain ⟨ a, b, hab, rfl ⟩ := hb'; cases lt_trichotomy a b <;> aesop;
    rw [ h_pairs, Finset.card_powersetCard ];
  convert h_pairs using 1;
  rw [ ← Finset.card_image_of_injective _ ( show Function.Injective ( fun e : { e : Fin G.p × Fin G.p // e.1 < e.2 } => e.val ) from fun a b h => by aesop ) ] ; congr ; ext ; aesop;
end PaperI.Split
