-- Prove2me | solution 2 for ULHC.MP.isPath_cons_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:31:03.912495+00:00
-- url     : https://prove2.me/submissions/6e777a85-aff7-474a-ac58-439538605b8c

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable {src mid tgt : α → Bool} {edge : α → α → Bool} {w : α → ℕ}
theorem solution {x y : α} {L : List α} :
    IsPath src mid tgt edge (x :: y :: L) ↔
      src x = true ∧ mid x = true ∧ edge x y = true ∧ IsTail mid tgt edge y L := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
