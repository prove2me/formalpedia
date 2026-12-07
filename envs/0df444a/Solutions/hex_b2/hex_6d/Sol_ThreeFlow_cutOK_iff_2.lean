-- Prove2me | solution 2 for ThreeFlow.cutOK_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:06:12.50464+00:00
-- url     : https://prove2.me/submissions/a422a537-e593-49c2-8eaf-09f783c9dab9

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
  exact Iff.rfl
