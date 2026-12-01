-- Prove2me | solution 1 for GreedyUniformity.map_equiv_isVertexOrder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:53:08.923252+00:00
-- url     : https://prove2.me/submissions/649caf97-a077-427d-840e-599614731857

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Theorems.hex_d5.hex_5d.Thm_GreedyUniformity_isVertexOrder_complete
public import Theorems.hex_93.hex_d1.Thm_GreedyUniformity_isVertexOrder_nodup
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (σ : Equiv.Perm V) {l : List V}
    (hl : IsVertexOrder l) :
    IsVertexOrder (l.map σ) := by
  apply (List.perm_ext_iff_of_nodup
    ((isVertexOrder_nodup hl).map σ.injective)
    (Finset.nodup_toList _)).2
  intro x
  constructor
  · intro hx
    simp
  · intro _
    apply List.mem_map.mpr
    refine ⟨σ.symm x, isVertexOrder_complete hl (σ.symm x), ?_⟩
    exact σ.apply_symm_apply x
end GreedyUniformity
