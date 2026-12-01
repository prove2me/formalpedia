-- Prove2me | solution 1 for GreedyUniformity.mixedSpider_adj_inner_outer_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:57:45.216154+00:00
-- url     : https://prove2.me/submissions/daacf0a1-58b7-46c8-9615-4355311f94dc

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
public import Theorems.hex_a8.hex_74.Thm_GreedyUniformity_mixedSpider_adj_center_inner
public import Theorems.hex_ef.hex_3f.Thm_GreedyUniformity_mixedSpider_adj_inner_center
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff


attribute [local simp] GreedyUniformity.mixedSpider_adj_center_inner
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_center

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k l : ℕ} (i j : Fin k) :
    (mixedSpider k l).Adj (.inner i) (.outer j) ↔ i = j := by
  simp [mixedSpider, mixedSpiderRel]
end GreedyUniformity
