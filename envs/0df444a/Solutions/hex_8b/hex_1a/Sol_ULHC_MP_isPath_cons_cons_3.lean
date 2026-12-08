-- Prove2me | solution 3 for ULHC.MP.isPath_cons_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:03:52.796426+00:00
-- url     : https://prove2.me/submissions/b877853b-fadb-40a5-9e95-8e572fe21015

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable {src mid tgt : α → Bool} {edge : α → α → Bool} {w : α → ℕ}
theorem solution {x y : α} {L : List α} :
    IsPath src mid tgt edge (x :: y :: L) ↔
      src x = true ∧ mid x = true ∧ edge x y = true ∧ IsTail mid tgt edge y L := by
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
  | (try unfold src; try unfold true; try unfold mid; first | rfl | ring | abel | norm_num | simp_all | grind)
