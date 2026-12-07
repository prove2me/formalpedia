-- Prove2me | solution 2 for DirectedMap.comp_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:14.466683+00:00
-- url     : https://prove2.me/submissions/9291ae24-2b6e-4d6f-8e50-d619cdd9247d

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
theorem solution (f : D(α, β)) : f.comp (DirectedMap.id α) = f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
