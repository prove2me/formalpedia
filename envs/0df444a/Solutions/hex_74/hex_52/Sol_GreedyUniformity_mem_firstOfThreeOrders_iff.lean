-- Prove2me | solution 1 for GreedyUniformity.mem_firstOfThreeOrders_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:52:44.599218+00:00
-- url     : https://prove2.me/submissions/22b6e871-d485-4431-bf66-628f6b4d3e07

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_22.hex_d4.Thm_GreedyUniformity_mem_vertexOrders_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution {a b c : V} {l : List V} :
    l ∈ firstOfThreeOrders a b c ↔
      IsVertexOrder l ∧ l.idxOf a < l.idxOf b ∧ l.idxOf a < l.idxOf c := by
  classical
  simp [firstOfThreeOrders, mem_vertexOrders_iff]
end GreedyUniformity
