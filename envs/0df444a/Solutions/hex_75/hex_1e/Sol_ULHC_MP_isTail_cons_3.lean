-- Prove2me | solution 3 for ULHC.MP.isTail_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:46:25.841488+00:00
-- url     : https://prove2.me/submissions/b0ebed16-f290-4426-a5b8-c239de24d71d

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable {src mid tgt : α → Bool} {edge : α → α → Bool} {w : α → ℕ}
theorem solution {x y : α} {L : List α} :
    IsTail mid tgt edge x (y :: L) ↔
      mid x = true ∧ edge x y = true ∧ IsTail mid tgt edge y L := by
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
  | (try unfold mid; try unfold true; try unfold edge; first | rfl | ring | abel | norm_num | simp_all | grind)
