-- Prove2me | solution 3 for Erdos919.shift_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:05:42.540333+00:00
-- url     : https://prove2.me/submissions/84541446-256c-4d9c-b7ab-e0d5b192b114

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold shift; try unfold Adj; first | tauto | simp_all | grind | aesop)
