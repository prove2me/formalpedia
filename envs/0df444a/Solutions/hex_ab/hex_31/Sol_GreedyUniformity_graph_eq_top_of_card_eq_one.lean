-- Prove2me | solution 1 for GreedyUniformity.graph_eq_top_of_card_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:02:02.660755+00:00
-- url     : https://prove2.me/submissions/47451fc8-7f2f-4755-8172-6cb15bf11587

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsContaining_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsExcluding_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (G : SimpleGraph V) (hcard : Fintype.card V = 1) :
    G = ⊤ := by
  have hs : Subsingleton V :=
    (Fintype.card_le_one_iff_subsingleton).1 (by omega)
  letI : Subsingleton V := hs
  ext u v
  simp only [SimpleGraph.top_adj]
  constructor
  · intro huv
    exact huv.ne
  · intro huv
    exact (huv (Subsingleton.elim u v)).elim
end GreedyUniformity
