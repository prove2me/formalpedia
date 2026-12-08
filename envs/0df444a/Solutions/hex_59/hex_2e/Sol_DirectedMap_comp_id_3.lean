-- Prove2me | solution 3 for DirectedMap.comp_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:12:40.894761+00:00
-- url     : https://prove2.me/submissions/dcd717f8-b4af-495b-b09c-ddf591f66c46

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
theorem solution (f : D(α, β)) : f.comp (DirectedMap.id α) = f := by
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
  | (try unfold f.comp; try unfold DirectedMap.id; first | rfl | simp_all | ring | omega | grind | aesop)
