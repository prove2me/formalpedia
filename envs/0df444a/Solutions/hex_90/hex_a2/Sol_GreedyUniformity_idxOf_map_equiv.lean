-- Prove2me | solution 1 for GreedyUniformity.idxOf_map_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:55:08.603165+00:00
-- url     : https://prove2.me/submissions/19465464-8330-4a47-9e7a-ae618c41d93d

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (σ : Equiv.Perm V) (l : List V) (x : V) :
    (l.map σ).idxOf (σ x) = l.idxOf x := by
  induction l with
  | nil => simp
  | cons a l ih =>
      by_cases h : a = x
      · subst a
        simp
      · have hs : σ a ≠ σ x := fun h' => h (σ.injective h')
        rw [List.map_cons, List.idxOf_cons_ne _ hs, List.idxOf_cons_ne _ h, ih]
end GreedyUniformity
