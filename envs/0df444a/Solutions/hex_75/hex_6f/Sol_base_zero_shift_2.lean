-- Prove2me | solution 2 for base_zero_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:11:18.167066+00:00
-- url     : https://prove2.me/submissions/6df23e84-1481-4d4c-a748-c853f13db7e5

import Definitions.hex_b3.hex_d9.Def_AutomataTheory_Sequences_Basic
import Definitions.hex_7a.hex_c4.Def_AutomataTheory_Sequences_Segments
set_option autoImplicit true
open Function Set
theorem solution (φ : ℕ → ℕ) :
    (φ · - φ 0) 0 = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
