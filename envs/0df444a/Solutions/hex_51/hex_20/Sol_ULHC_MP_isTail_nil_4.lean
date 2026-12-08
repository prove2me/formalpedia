-- Prove2me | solution 4 for ULHC.MP.isTail_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:02:03.174382+00:00
-- url     : https://prove2.me/submissions/2b8bc19b-868e-42aa-8919-a8ad4168821b

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable {src mid tgt : α → Bool} {edge : α → α → Bool} {w : α → ℕ}
theorem solution {x : α} : IsTail mid tgt edge x [] ↔ tgt x = true := by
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
  | (try unfold IsTail; try unfold mid; try unfold tgt; first | rfl | simp_all | ring | omega | grind | aesop)
