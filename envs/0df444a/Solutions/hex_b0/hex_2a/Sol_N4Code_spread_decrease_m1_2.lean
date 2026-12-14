-- Prove2me | solution 2 for N4Code.spread_decrease_m1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:20:56.799004+00:00
-- url     : https://prove2.me/submissions/c6a946b5-403b-4fb6-afb9-f6c48d4d087f

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
theorem solution {a b c : ℕ} (h1 : c ≤ b) (h2 : b ≤ a) (hsp : 2 ≤ a - c) :
    max (a - 1) (max b (c + 1)) - min (a - 1) (min b (c + 1)) < a - c := by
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
  | (try unfold max; try unfold min; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
