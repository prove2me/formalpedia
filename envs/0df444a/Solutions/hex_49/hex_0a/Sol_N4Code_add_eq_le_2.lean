-- Prove2me | solution 2 for N4Code.add_eq_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:43:44.992759+00:00
-- url     : https://prove2.me/submissions/22ebad0e-c403-44e2-a584-121a25a462a5

import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution {a b c : ℕ} (h : a + c = b) : a ≤ b := by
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
