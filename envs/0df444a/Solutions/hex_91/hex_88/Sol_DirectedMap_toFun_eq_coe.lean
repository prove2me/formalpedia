-- Prove2me | solution 1 for DirectedMap.toFun_eq_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:14:23.86972+00:00
-- url     : https://prove2.me/submissions/739c1b07-b98b-4a27-8ede-320c8b0409df

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map

set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
namespace DirectedMap
theorem _root_.solution {f : D(α, β)} : f.toFun = (f : α → β) := rfl
end DirectedMap
