-- Prove2me | solution 2 for DirectedMap.coe_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:15.094586+00:00
-- url     : https://prove2.me/submissions/4b1bcf2c-d8fb-42bd-99cb-125bf51d4a9b

import Mathlib
import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
theorem solution : ⇑(DirectedMap.id α) = id := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold DirectedMap.id; first | rfl | simp_all | ring | omega | grind | aesop)
