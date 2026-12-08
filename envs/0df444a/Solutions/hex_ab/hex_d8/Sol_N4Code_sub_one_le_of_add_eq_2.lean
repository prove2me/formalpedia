-- Prove2me | solution 2 for N4Code.sub_one_le_of_add_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:19:18.54313+00:00
-- url     : https://prove2.me/submissions/18b84b5c-91df-4f99-9c1d-325dbef1bb3f

import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution {a b c : ℕ} (h : a + c = b) (hc : c ≤ 1) : b - 1 ≤ a := by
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
