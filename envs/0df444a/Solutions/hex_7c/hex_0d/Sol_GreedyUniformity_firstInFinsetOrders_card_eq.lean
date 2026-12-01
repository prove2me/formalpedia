-- Prove2me | solution 1 for GreedyUniformity.firstInFinsetOrders_card_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:00:42.370397+00:00
-- url     : https://prove2.me/submissions/e26c398d-1df5-4fa5-aab5-b2d5968c5dc0

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Theorems.hex_63.hex_43.Thm_GreedyUniformity_mem_firstInFinsetOrders_iff
public import Theorems.hex_93.hex_5a.Thm_GreedyUniformity_firstInFinset_map_swap
public import Theorems.hex_79.hex_39.Thm_GreedyUniformity_map_equiv_isVertexOrder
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
    {R : Finset V} (hR : R.Nonempty)
    {a b : V} (ha : a ∈ R) (hb : b ∈ R) :
    (firstInFinsetOrders R hR a).card =
      (firstInFinsetOrders R hR b).card := by
  classical
  by_cases hab : a = b
  · subst b
    rfl
  · let σ : Equiv.Perm V := Equiv.swap a b
    apply Finset.card_bij (fun order _ => order.map σ)
    · intro order hmem
      rcases (mem_firstInFinsetOrders_iff).1 hmem with
        ⟨horder, hfirst⟩
      apply (mem_firstInFinsetOrders_iff).2
      refine ⟨map_equiv_isVertexOrder σ horder, ?_⟩
      simpa [σ] using
        (firstInFinset_map_swap hR ha hb hab horder hfirst)
    · intro x hx y hy hxy
      exact (List.map_injective_iff.mpr σ.injective) hxy
    · intro order hmem
      rcases (mem_firstInFinsetOrders_iff).1 hmem with
        ⟨horder, hfirst⟩
      refine ⟨order.map σ, ?_, ?_⟩
      · apply (mem_firstInFinsetOrders_iff).2
        refine ⟨map_equiv_isVertexOrder σ horder, ?_⟩
        have hback :=
          firstInFinset_map_swap hR hb ha (Ne.symm hab) horder hfirst
        simpa [σ, Equiv.swap_comm] using hback
      · simpa [List.map_map, Function.comp_def, σ] using
          (rfl : order = order)
end GreedyUniformity
