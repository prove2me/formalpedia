-- Prove2me | solution 1 for GreedyUniformity.greedyScan_mem_or_adj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:47:24.421608+00:00
-- url     : https://prove2.me/submissions/cc9fdd0e-e3d4-455d-a418-7eb568007ca5

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Theorems.hex_ff.hex_02.Thm_GreedyUniformity_greedyScan_subset

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution (I : Finset V) (l : List V) {w : V}
    (hw : w ∈ l) :
    w ∈ greedyScan G I l ∨ ∃ u ∈ greedyScan G I l, G.Adj u w := by
  induction l generalizing I with
  | nil => simp at hw
  | cons v l ih =>
      simp only [List.mem_cons] at hw
      rcases hw with hw | hw
      · subst w
        simp only [greedyScan]
        unfold greedyStep
        split_ifs with h
        · right
          rcases h with ⟨u, hu, huv⟩
          exact ⟨u, greedyScan_subset G I l hu, huv⟩
        · left
          exact greedyScan_subset G (insert v I) l (Finset.mem_insert_self v I)
      · simpa only [greedyScan] using
          (ih (I := greedyStep G I v) hw)
end GreedyUniformity
