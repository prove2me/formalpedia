-- Prove2me | solution 1 for SixFlow.MG.zmod2_add_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:01:08.966138+00:00
-- url     : https://prove2.me/submissions/ebfcdc2d-605e-4d60-8957-f3dbd9fb4174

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
theorem _root_.solution (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl
end SixFlow.MG
