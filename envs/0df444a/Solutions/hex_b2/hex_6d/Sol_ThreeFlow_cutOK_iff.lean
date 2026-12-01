-- Prove2me | solution 1 for ThreeFlow.cutOK_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:01:55.378511+00:00
-- url     : https://prove2.me/submissions/a5624826-9a79-406b-9dfa-3a52517493fd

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
namespace ThreeFlow
theorem _root_.solution (d : ℕ) (b : ZMod 3) : CutOK d b ↔ 6 ≤ d ∨ (d = 5 ∧ b ≠ 0) ∨ (d = 4 ∧ b = 0) :=
  Iff.rfl
end ThreeFlow
