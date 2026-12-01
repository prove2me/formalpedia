-- Prove2me | solution 1 for ThreeFlow.zmod3_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:01:05.152142+00:00
-- url     : https://prove2.me/submissions/5551273b-e963-472d-84b3-64d5e6e35b5f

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
theorem _root_.solution (b : ZMod 3) : b = 0 ∨ b = 1 ∨ b = -1 := by
  revert b; decide
end ThreeFlow
