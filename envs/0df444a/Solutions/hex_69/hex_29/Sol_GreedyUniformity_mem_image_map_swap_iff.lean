-- Prove2me | solution 1 for GreedyUniformity.mem_image_map_swap_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:59:11.496433+00:00
-- url     : https://prove2.me/submissions/a891ab15-cf5b-4c8e-ab4d-6d924b4b0b8c

module
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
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
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution (x y : V) (s : Finset (List V)) (l : List V) :
    l ∈ s.image (fun q => q.map (Equiv.swap x y)) ↔
      l.map (Equiv.swap x y) ∈ s := by
  classical
  constructor
  · intro hl
    rcases Finset.mem_image.mp hl with ⟨q, hq, hql⟩
    subst l
    simpa [List.map_map, Function.comp_def] using hq
  · intro hl
    apply Finset.mem_image.mpr
    refine ⟨l.map (Equiv.swap x y), hl, ?_⟩
    simpa [List.map_map, Function.comp_def]
end GreedyUniformity
