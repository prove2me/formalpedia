-- Prove2me | solution 1 for ThreeFlow.Ends.kappa_one_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:24:15.276356+00:00
-- url     : https://prove2.me/submissions/3c3b33f2-43dc-4684-8ecc-1660002a164a

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Theorems.hex_b7.hex_c9.Thm_ThreeFlow_Ends_kappa_one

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
theorem _root_.solution (h : Ends M e a b) (hab : a ≠ b) :
    kappa M (fun _ => 1) a e * kappa M (fun _ => 1) a e = 1 := by
  rcases h.kappa_one hab with h' | h' <;> rw [h'] <;> ring
end Ends
end ThreeFlow
