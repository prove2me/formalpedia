-- Prove2me | solution 1 for SixFlow.MG.sum_bd_set
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:58:14.458824+00:00
-- url     : https://prove2.me/submissions/a65318f6-3e8f-4baa-995e-dc1d5e5168ca

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG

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
      ∑ e ∈ M.act, ((if M.tgt e ∈ S then f e else 0) - (if M.src e ∈ S then f e else 0)) := by
  simp only [bd]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_sub_distrib]
  simp [Finset.sum_ite_eq']
end SixFlow.MG
