-- Prove2me | solution 1 for TuranStability.CliqueRemoval.clique_removal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:08:38.057803+00:00
-- url     : https://prove2.me/submissions/37f6d872-819b-4ac0-bd07-e8e1cda33bbb

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
public import Theorems.hex_d8.hex_45.Thm_TuranStability_CliqueRemoval_le_card_cliqueFinset_of_deleteFar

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
