-- Prove2me | solution 1 for GreedyUniformity.precedes_map_equiv_iff_firstIn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:58:01.285165+00:00
-- url     : https://prove2.me/submissions/133207b7-e01c-4d1b-a4f5-7afb9e24d130

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Theorems.hex_b6.hex_11.Thm_GreedyUniformity_precedes_map_equiv_firstIn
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
    (σ : Equiv.Perm V) (order : List V) (a b : V) :
    Precedes (order.map σ) (σ a) (σ b) ↔ Precedes order a b := by
  constructor
  · intro h
    have h' := precedes_map_equiv_firstIn (σ := σ.symm) h
    simpa [List.map_map, Function.comp_def] using h'
  · intro h
    exact precedes_map_equiv_firstIn σ h
end GreedyUniformity
