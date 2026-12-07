-- Prove2me | solution 2 for CircuitComplexity.AONOp.eval_two_and
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:56.775717+00:00
-- url     : https://prove2.me/submissions/02c7a240-a87d-43ba-8682-924808253c24

module
public import Definitions.hex_71.hex_9b.Def_LeanPool_CircuitComplexity_Basic
public import Definitions.hex_cc.hex_28.Def_LeanPool_CircuitComplexity_AON_Defs
set_option autoImplicit true
@[expose] public section
public section
open CircuitComplexity
theorem solution (inputs : BitString 2) :
    AONOp.eval .and 2 inputs = (inputs 0 && inputs 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
