-- Prove2me | solution 1 for DirectedMap.prod_const_fst_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:18:22.838989+00:00
-- url     : https://prove2.me/submissions/7082059e-55fa-4cae-a5b0-a159470bcae0

import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
import Definitions.hex_60.hex_38.Def_Lean4_monotone_path
import Definitions.hex_ee.hex_0f.Def_Lean4_constructions

set_option autoImplicit true
open DirectedMap
open scoped unitInterval
universe u v
variable {α β γ δ : Type*}  [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
namespace DirectedMap
theorem _root_.solution (F : D(α × β, γ)) (a : α) (b : β) :
  DirectedMap.prod_const_fst F a b = F (a, b) := rfl
end DirectedMap
