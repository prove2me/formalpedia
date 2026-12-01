-- Prove2me | solution 1 for GreedyUniformity.firstInFinset_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:54:04.444566+00:00
-- url     : https://prove2.me/submissions/089a2281-8cc9-4935-b522-1685c16a80ec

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
    (R : Finset V) (hR : R.Nonempty) (order : List V) :
    firstInFinset R hR order ∈ R := by
  unfold firstInFinset
  simpa using
    (Function.argminOn_mem
      (fun x : V => order.idxOf x) (↑R : Set V) (by simpa using hR))
end GreedyUniformity
