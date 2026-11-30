-- Prove2me | solution 1 for GraphRemoval.graph_removal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:48:28.986279+00:00
-- url     : https://prove2.me/submissions/5d7bab11-a5d9-4492-a361-20d394e5441e

module
public import Mathlib
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Definitions.hex_36.hex_a7.Def_RemovalLib_GraphRemoval
public import Theorems.hex_4e.hex_ea.Thm_GraphRemoval_le_labelledCopyCount_of_deleteFar

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open GraphRemoval
namespace GraphRemoval
theorem _root_.solution {β : Type} [Fintype β] (H : SimpleGraph β) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], (G.labelledCopyCount H : ℝ) < δ * card α ^ card β →
        ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
          (#G.edgeFinset - #G'.edgeFinset : ℝ) < ε * (card α ^ 2 : ℕ) ∧ H.Free G' := by
  obtain ⟨δ, hδ, h⟩ := le_labelledCopyCount_of_deleteFar H hε
  refine ⟨δ, hδ, fun α _ _ G _ hG => ?_⟩
  by_contra! h'
  refine hG.not_ge (h α G (deleteFar_iff.2 ?_))
  intro G' _ hG' hG''
  exact le_of_not_gt fun i ↦ hG'' (h' G' hG' _ i)
end GraphRemoval
