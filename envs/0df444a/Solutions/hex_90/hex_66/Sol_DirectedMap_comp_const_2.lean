-- Prove2me | solution 2 for DirectedMap.comp_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:04.699478+00:00
-- url     : https://prove2.me/submissions/4eebac08-2705-4fbe-a560-7784cad368b4

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
theorem solution (f : D(β, γ)) (b : β) : f.comp (const α b) = const α (f b) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
