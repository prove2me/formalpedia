-- Prove2me | solution 1 for DirectedMap.prod_const_snd_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:18:33.62407+00:00
-- url     : https://prove2.me/submissions/c2b8eb63-ff4a-41cd-953d-1f552d48dd8e

import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
import Definitions.hex_60.hex_38.Def_Lean4_monotone_path
import Definitions.hex_ee.hex_0f.Def_Lean4_constructions

set_option autoImplicit true
open DirectedMap
open scoped unitInterval
universe u v
variable {α β γ δ : Type*}  [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
namespace DirectedMap
theorem _root_.solution (F : D(α × β, γ)) (b : β) (a : α) :
  DirectedMap.prod_const_snd F b a = F (a, b) := rfl
end DirectedMap
