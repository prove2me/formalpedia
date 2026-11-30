-- Prove2me | solution 1 for DirectedMap.id_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:14:27.105487+00:00
-- url     : https://prove2.me/submissions/0bec3598-38dc-4cdf-84fe-24bcb4662349

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map

set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
namespace DirectedMap
theorem _root_.solution (a : α) : DirectedMap.id α a = a := rfl
end DirectedMap
