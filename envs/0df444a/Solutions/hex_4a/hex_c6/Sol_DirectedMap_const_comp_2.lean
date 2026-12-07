-- Prove2me | solution 2 for DirectedMap.const_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:49.570716+00:00
-- url     : https://prove2.me/submissions/1399ab34-e263-4ee7-b298-fe25396f1119

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
theorem solution (c : γ) (f : D(α, β)) : (const β c).comp f = const α c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
