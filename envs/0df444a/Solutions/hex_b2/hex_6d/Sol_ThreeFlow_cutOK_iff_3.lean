-- Prove2me | solution 3 for ThreeFlow.cutOK_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:51.799225+00:00
-- url     : https://prove2.me/submissions/12a0216a-e9b7-4334-9509-4425625e5b47

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
theorem solution (d : ℕ) (b : ZMod 3) : CutOK d b ↔ 6 ≤ d ∨ (d = 5 ∧ b ≠ 0) ∨ (d = 4 ∧ b = 0) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold CutOK; first | tauto | simp_all | grind | aesop)
