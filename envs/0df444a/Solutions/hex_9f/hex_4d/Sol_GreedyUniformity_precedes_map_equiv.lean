-- Prove2me | solution 1 for GreedyUniformity.precedes_map_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:59:02.548757+00:00
-- url     : https://prove2.me/submissions/df4fafe8-4e1f-4ffc-949a-c35027c170f4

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
namespace GreedyUniformity
theorem _root_.solution (σ : Equiv.Perm V) {l : List V} {u v : V}
    (h : Precedes l u v) :
    Precedes (l.map σ) (σ u) (σ v) := by
  rcases h with ⟨a, b, c, rfl⟩
  refine ⟨a.map σ, b.map σ, c.map σ, ?_⟩
  simp [List.map_append, List.append_assoc]
end GreedyUniformity
