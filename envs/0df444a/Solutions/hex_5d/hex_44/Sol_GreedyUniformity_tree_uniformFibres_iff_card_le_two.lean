-- Prove2me | solution 1 for GreedyUniformity.tree_uniformFibres_iff_card_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:15:19.700337+00:00
-- url     : https://prove2.me/submissions/b0676172-e320-4fc1-8a5d-868270aefc78

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
public import Theorems.hex_d0.hex_73.Thm_GreedyUniformity_uniformFibres_of_card_le_two
public import Theorems.hex_9b.hex_c6.Thm_GreedyUniformity_tree_not_uniformFibres_of_three_le_card


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    UniformFibres G ↔ Fintype.card V ≤ 2 := by
  constructor
  · intro hU
    by_contra hnot
    have hthree : 3 ≤ Fintype.card V := by omega
    exact tree_not_uniformFibres_of_three_le_card G hT hthree hU
  · exact uniformFibres_of_card_le_two G
end GreedyUniformity
