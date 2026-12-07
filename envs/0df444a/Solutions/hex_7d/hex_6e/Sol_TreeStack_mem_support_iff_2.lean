-- Prove2me | solution 2 for TreeStack.mem_support_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:46.485988+00:00
-- url     : https://prove2.me/submissions/b94e4304-82f0-422f-aa15-fa296ff2a144

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Definitions.hex_5c.hex_a5.Def_TreeStack_Basic
set_option autoImplicit false
open TreeStack
theorem solution {V : Type*} {C : Configuration V} {v : V} :
    v ∈ support C ↔ 0 < C v := by 
  exact Iff.rfl
