-- Prove2me | solution 3 for ULHC.MP.B_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:38.20551+00:00
-- url     : https://prove2.me/submissions/c9982444-b0c1-41ce-8087-cb8b94975219

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable [DecidableEq α]
variable (NL : List α) (src mid tgt : α → Bool) (edge : α → α → Bool) (w : α → ℕ)
theorem solution (x : α) : B NL mid tgt edge w 0 x = none := by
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
  | (try unfold mid; try unfold tgt; try unfold edge; first | rfl | simp_all | ring | omega | grind | aesop)
