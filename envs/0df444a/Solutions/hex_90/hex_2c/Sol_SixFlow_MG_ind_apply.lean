-- Prove2me | solution 1 for SixFlow.MG.ind_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:59:19.457725+00:00
-- url     : https://prove2.me/submissions/09d772fa-df2f-4988-8f18-d0c458b916c1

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
theorem _root_.solution (F : Finset E) (a : A) (e : E) : ind F a e = if e ∈ F then a else 0 := rfl
end SixFlow.MG
