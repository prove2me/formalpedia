-- Prove2me | solution 1 for SixFlow.MG.bd_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:57:10.609104+00:00
-- url     : https://prove2.me/submissions/df9d6c63-5fd4-49da-9ac3-6a0fca0daa7a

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
theorem _root_.solution (f g : E → A) : M.bd (f + g) = M.bd f + M.bd g := by
  funext v
  simp only [bd, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> abel
end SixFlow.MG
