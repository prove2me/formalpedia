-- Prove2me | solution 1 for GreedyUniformity.maximalIndependentSets_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:51:59.032498+00:00
-- url     : https://prove2.me/submissions/31609dc3-eec5-4477-ab19-0cc7c0920ab2

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_2c.hex_2f.Thm_GreedyUniformity_greedyOutput_maximal

attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) :
    (maximalIndependentSets G).Nonempty := by
  classical
  let l : List V := Finset.univ.toList
  have hl : IsVertexOrder l := by
    exact List.Perm.refl _
  refine ⟨greedyOutput G l, ?_⟩
  exact (mem_maximalIndependentSets_iff G).2 (greedyOutput_maximal G hl)
end GreedyUniformity
