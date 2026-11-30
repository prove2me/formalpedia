-- Prove2me | solution 1 for Montgomery.k_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:10:07.568605+00:00
-- url     : https://prove2.me/submissions/0c7636e5-fba2-4df1-abeb-390e854b284d

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution : k G part ∅ = 1 := by
  unfold k cl
  rw [card_eq_one]
  refine ⟨∅, ?_⟩
  ext t
  simp only [mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, card_empty,
    image_eq_empty, mem_singleton, card_eq_zero]
  constructor
  · rintro ⟨⟨_, rfl⟩, _⟩
    rfl
  · rintro rfl
    exact ⟨⟨by simp, rfl⟩, rfl⟩
end Montgomery
