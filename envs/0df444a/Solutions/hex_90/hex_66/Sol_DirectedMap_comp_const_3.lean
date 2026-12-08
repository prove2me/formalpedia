-- Prove2me | solution 3 for DirectedMap.comp_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:03:00.641694+00:00
-- url     : https://prove2.me/submissions/1d2856bc-ef74-41d1-baee-1cf67b7c08bf

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
theorem solution (f : D(β, γ)) (b : β) : f.comp (const α b) = const α (f b) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold f.comp; try unfold const; first | rfl | ring | abel | norm_num | simp_all | grind)
