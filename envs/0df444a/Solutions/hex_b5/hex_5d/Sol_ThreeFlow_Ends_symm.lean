-- Prove2me | solution 1 for ThreeFlow.Ends.symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:22:38.204159+00:00
-- url     : https://prove2.me/submissions/a463e901-d783-4f3e-9459-6b116d2a2b7c

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {e : E} {a b : V}
namespace ThreeFlow
namespace Ends
theorem _root_.solution (h : Ends M e a b) : Ends M e b a := ⟨h.1, h.2.symm⟩
end Ends
end ThreeFlow
