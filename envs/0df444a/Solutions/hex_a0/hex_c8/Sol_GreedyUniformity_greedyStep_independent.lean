-- Prove2me | solution 1 for GreedyUniformity.greedyStep_independent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:45:51.558909+00:00
-- url     : https://prove2.me/submissions/b03a8fab-35e1-4522-bf68-1ac673826c5d

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution {I : Finset V} {v : V}
    (hI : IsIndependent G I) : IsIndependent G (greedyStep G I v) := by
  unfold greedyStep
  split_ifs with h
  · exact hI
  · intro a ha b hb hab
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact G.irrefl hab
      · exact h ⟨b, hb, G.adj_symm hab⟩
    · rcases hb with rfl | hb
      · exact h ⟨a, ha, hab⟩
      · exact hI ha hb hab
end GreedyUniformity
