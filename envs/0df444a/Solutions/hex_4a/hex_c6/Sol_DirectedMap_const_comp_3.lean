-- Prove2me | solution 3 for DirectedMap.const_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:02:58.672436+00:00
-- url     : https://prove2.me/submissions/455a84c8-e9b3-49b8-b1e5-d4c7464eb8e6

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
theorem solution (c : γ) (f : D(α, β)) : (const β c).comp f = const α c := by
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
  | (try unfold const; try unfold comp; first | rfl | ring | abel | norm_num | simp_all | grind)
