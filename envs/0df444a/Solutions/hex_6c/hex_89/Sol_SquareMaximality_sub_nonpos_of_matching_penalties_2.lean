-- Prove2me | solution 2 for SquareMaximality.sub_nonpos_of_matching_penalties
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:17:22.381988+00:00
-- url     : https://prove2.me/submissions/35a325b6-3f34-4dda-8a79-d15caa4f28e0

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
variable {a b c κ d : ℝ}
theorem solution
    (hab : a - b ≤ -κ * d) (hbc : b - c ≤ κ * d) :
    a - c ≤ 0 := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
