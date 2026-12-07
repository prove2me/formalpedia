-- Prove2me | solution 2 for Erdos919.shift_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:48:21.652339+00:00
-- url     : https://prove2.me/submissions/de77fa22-76d2-4165-8fa1-c9042b9d27a0

module
public import Mathlib
public import Definitions.hex_36.hex_17.Def_Erdos919Palomar_Solution
set_option autoImplicit false
@[expose] public section
public section
universe u
open Cardinal Ordinal Set SimpleGraph
open Erdos919
noncomputable section
variable (I : Type*) [LinearOrder I]
variable {I}
theorem solution {p q : {p : I × I // p.1 < p.2}} :
    (shift I).Adj p q ↔ (p.1.2 = q.1.1 ∨ q.1.2 = p.1.1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
