-- Prove2me | solution 2 for N4Code.sub_two_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:53:39.051422+00:00
-- url     : https://prove2.me/submissions/6ad53f12-69a1-4f25-850e-6adaa8086223

import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution {a b : ℕ} (h : a ≤ b) : a - 2 ≤ b - 2 := by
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
