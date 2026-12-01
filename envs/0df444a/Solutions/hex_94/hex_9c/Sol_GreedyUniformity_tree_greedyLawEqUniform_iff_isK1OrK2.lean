-- Prove2me | solution 1 for GreedyUniformity.tree_greedyLawEqUniform_iff_isK1OrK2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:18:11.926949+00:00
-- url     : https://prove2.me/submissions/7dca6072-b239-41ae-b4c6-19c050b0801d

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
public import Theorems.hex_43.hex_4d.Thm_GreedyUniformity_tree_isK1OrK2_iff_card_eq_one_or_two
public import Theorems.hex_19.hex_58.Thm_GreedyUniformity_tree_greedyLawEqUniform_iff_card_eq_one_or_two

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    GreedyLawEqUniform G ↔ IsK1OrK2 G := by
  rw [tree_greedyLawEqUniform_iff_card_eq_one_or_two G hT]
  exact (tree_isK1OrK2_iff_card_eq_one_or_two G hT).symm
end GreedyUniformity
