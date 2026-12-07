-- Prove2me | solution 2 for ULHC.MP.B_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:31:11.686485+00:00
-- url     : https://prove2.me/submissions/16f9f1f4-6ee9-4ea2-b90a-61b0467447af

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable [DecidableEq α]
variable (NL : List α) (src mid tgt : α → Bool) (edge : α → α → Bool) (w : α → ℕ)
theorem solution (x : α) : B NL mid tgt edge w 0 x = none := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
