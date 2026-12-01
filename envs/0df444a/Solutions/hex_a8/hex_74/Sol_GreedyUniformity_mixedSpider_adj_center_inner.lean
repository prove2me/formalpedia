-- Prove2me | solution 1 for GreedyUniformity.mixedSpider_adj_center_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:55:43.91102+00:00
-- url     : https://prove2.me/submissions/deb4b395-300b-482c-879d-f49659386054

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k l : ℕ} (i : Fin k) :
    (mixedSpider k l).Adj .center (.inner i) := by
  simp [mixedSpider, mixedSpiderRel]
end GreedyUniformity
