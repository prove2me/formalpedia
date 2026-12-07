-- Prove2me | solution 2 for ULHC.MP.isTail_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:15:38.551961+00:00
-- url     : https://prove2.me/submissions/3820a91d-7a32-48fc-9608-67f4b572756f

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable {src mid tgt : α → Bool} {edge : α → α → Bool} {w : α → ℕ}
theorem solution {x y : α} {L : List α} :
    IsTail mid tgt edge x (y :: L) ↔
      mid x = true ∧ edge x y = true ∧ IsTail mid tgt edge y L := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
