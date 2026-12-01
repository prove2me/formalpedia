-- Prove2me | solution 1 for GreedyUniformity.mem_firstInFinsetOrders_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:57:12.729448+00:00
-- url     : https://prove2.me/submissions/1bc4db52-22af-42d5-901a-430df8c69f05

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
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
theorem _root_.solution
    {R : Finset V} {hR : R.Nonempty} {a : V} {order : List V} :
    order ∈ firstInFinsetOrders R hR a ↔
      IsVertexOrder order ∧ firstInFinset R hR order = a := by
  classical
  simp [firstInFinsetOrders, mem_vertexOrders_iff]
end GreedyUniformity
