-- Prove2me | solution 2 for DirectedMap.prod_const_fst_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.05795+00:00
-- url     : https://prove2.me/submissions/68188e98-67d2-4e35-9ea1-0e92eda37d7b

import Mathlib
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
import Definitions.hex_60.hex_38.Def_Lean4_monotone_path
import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
set_option autoImplicit true
open DirectedMap
open scoped unitInterval
universe u v
variable {α β γ δ : Type*}  [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
theorem solution (F : D(α × β, γ)) (a : α) (b : β) :
  DirectedMap.prod_const_fst F a b = F (a, b) := by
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
  | (try unfold DirectedMap.prod_const_fst; first | rfl | simp_all | ring | omega | grind | aesop)
