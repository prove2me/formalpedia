-- Prove2me | solution 3 for Sendov.three_add_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:43:49.339173+00:00
-- url     : https://prove2.me/submissions/50847299-99ac-40ca-9919-211628c214e4

import Definitions.hex_62.hex_06.Def_Sendov_Defs
import Definitions.hex_4f.hex_fb.Def_Sendov_Common_Basic
set_option autoImplicit false
open Sendov
variable {n : ℕ} {α t : ℝ}
theorem solution (hα : 0 ≤ α) : (0 : ℝ) < 3 + α := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
