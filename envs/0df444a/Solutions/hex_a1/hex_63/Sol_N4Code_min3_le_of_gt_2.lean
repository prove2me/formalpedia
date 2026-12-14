-- Prove2me | solution 2 for N4Code.min3_le_of_gt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:48.651783+00:00
-- url     : https://prove2.me/submissions/c2ff372d-e9b4-434e-9988-2653fda00675

import Mathlib
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution {a b c d : ℕ} (ha : d < a) (hc : d < c) (hm : min a (min b c) ≤ d) :
    b ≤ d := by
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
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
