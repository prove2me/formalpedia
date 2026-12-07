-- Prove2me | solution 3 for ULHC.MP.isTail_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:00.201155+00:00
-- url     : https://prove2.me/submissions/0ffaf47e-e106-4ae7-a259-741f57ac0971

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable {src mid tgt : α → Bool} {edge : α → α → Bool} {w : α → ℕ}
theorem solution {x : α} : IsTail mid tgt edge x [] ↔ tgt x = true := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
