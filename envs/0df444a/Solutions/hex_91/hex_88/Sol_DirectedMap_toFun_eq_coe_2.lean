-- Prove2me | solution 2 for DirectedMap.toFun_eq_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:18.359777+00:00
-- url     : https://prove2.me/submissions/1a6c515d-c787-417b-a782-944e68de2307

import Mathlib
import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
theorem solution {f : D(α, β)} : f.toFun = (f : α → β) := by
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
