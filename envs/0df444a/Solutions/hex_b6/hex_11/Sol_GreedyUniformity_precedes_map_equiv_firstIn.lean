-- Prove2me | solution 1 for GreedyUniformity.precedes_map_equiv_firstIn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:57:08.964606+00:00
-- url     : https://prove2.me/submissions/3bfe05a2-f9d9-4189-af05-174c70836c1a

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (σ : Equiv.Perm V) {order : List V} {a b : V}
    (h : Precedes order a b) :
    Precedes (order.map σ) (σ a) (σ b) := by
  rcases h with ⟨p, q, r, rfl⟩
  refine ⟨p.map σ, q.map σ, r.map σ, ?_⟩
  simp [List.map_append, List.append_assoc]
end GreedyUniformity
