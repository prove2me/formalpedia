-- Prove2me | solution 1 for SixFlow.MG.sum_bd_set_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:00:09.081528+00:00
-- url     : https://prove2.me/submissions/21477126-55ae-4418-aef9-1471673d9641

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_8e.hex_15.Thm_SixFlow_MG_sum_bd_set

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
namespace SixFlow.MG
theorem _root_.solution (f : E → A) (S : Finset V) :
    ∑ v ∈ S, M.bd f v =
      ∑ e ∈ M.cut S, ((if M.tgt e ∈ S then f e else 0) - (if M.src e ∈ S then f e else 0)) := by
  rw [sum_bd_set, cut, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp_all
end SixFlow.MG
