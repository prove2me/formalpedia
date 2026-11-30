-- Prove2me | solution 1 for CliqueRemoval.clique_removal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:22:35.605459+00:00
-- url     : https://prove2.me/submissions/f20827e6-abb6-478c-bcf1-ae19f5deaaab

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Theorems.hex_f9.hex_1b.Thm_CliqueRemoval_le_card_cliqueFinset_of_deleteFar

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}
namespace CliqueRemoval
theorem _root_.solution (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], (#(G.cliqueFinset r) : ℝ) < δ * card α ^ r →
        ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
          (#G.edgeFinset - #G'.edgeFinset : ℝ) < ε * (card α ^ 2 : ℕ) ∧ G'.CliqueFree r := by
  obtain ⟨δ, hδ, h⟩ := le_card_cliqueFinset_of_deleteFar r hε
  refine ⟨δ, hδ, fun α _ _ G _ hG ↦ ?_⟩
  by_contra! h'
  refine hG.not_ge (h α G (deleteFar_iff.2 ?_))
  intro G' _ hG' hG''
  exact le_of_not_gt fun i ↦ h' G' hG' _ i hG''
end CliqueRemoval
