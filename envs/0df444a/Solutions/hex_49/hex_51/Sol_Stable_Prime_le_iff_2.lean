-- Prove2me | solution 2 for Stable.Prime.le_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:03:23.663913+00:00
-- url     : https://prove2.me/submissions/5bb2fd5d-edcd-40dc-945f-a6cafe91cf4b

import Definitions.hex_df.hex_b6.Def_EventStructures_Stable_Basic
import Definitions.hex_c2.hex_fa.Def_EventStructures_Stable_Prime
set_option autoImplicit true
open ConfFamily
variable {L : Type*} {F : ConfFamily L}
open Stable
open Stable.Prime
theorem solution {p q : Prime F} : p ≤ q ↔ p.val ⊆ q.val := by 
  exact Iff.rfl
