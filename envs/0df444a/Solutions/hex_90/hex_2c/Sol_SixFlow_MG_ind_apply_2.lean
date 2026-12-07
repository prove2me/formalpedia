-- Prove2me | solution 2 for SixFlow.MG.ind_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:50.232905+00:00
-- url     : https://prove2.me/submissions/8e99a0ac-39ea-416b-b451-e1530cb3b9d1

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
theorem solution (F : Finset E) (a : A) (e : E) : ind F a e = if e ∈ F then a else 0 := by 
  rfl
