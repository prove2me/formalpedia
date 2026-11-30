-- Prove2me | solution 1 for DirectedMap.coe_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:14:26.19402+00:00
-- url     : https://prove2.me/submissions/68065083-099b-463b-a473-a38f41e300de

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map

set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
namespace DirectedMap
theorem _root_.solution : ⇑(DirectedMap.id α) = id := rfl
end DirectedMap
