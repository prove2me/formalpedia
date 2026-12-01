-- Prove2me | solution 1 for ThreeFlow.not_roomy_five
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:42:55.635298+00:00
-- url     : https://prove2.me/submissions/8fdde386-6b27-4fb4-b51c-73c3080ebc89

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
namespace ThreeFlow
theorem _root_.solution {b : ZMod 3} : ¬ Roomy 5 b := by
  unfold Roomy
  omega
end ThreeFlow
