-- Prove2me | solution 1 for GreedyUniformity.mixedSpider_adj_outer_inner_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:58:56.122159+00:00
-- url     : https://prove2.me/submissions/13a59fcb-dcea-439b-bb50-4c350336a556

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
public import Theorems.hex_a8.hex_74.Thm_GreedyUniformity_mixedSpider_adj_center_inner
public import Theorems.hex_ef.hex_3f.Thm_GreedyUniformity_mixedSpider_adj_inner_center
public import Theorems.hex_7d.hex_8d.Thm_GreedyUniformity_mixedSpider_adj_inner_outer_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff


attribute [local simp] GreedyUniformity.mixedSpider_adj_center_inner
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_outer_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k l : ℕ} (i j : Fin k) :
    (mixedSpider k l).Adj (.outer i) (.inner j) ↔ i = j := by
  rw [SimpleGraph.adj_comm]
  simpa [eq_comm] using
    (mixedSpider_adj_inner_outer_iff (k := k) (l := l) j i)
end GreedyUniformity
